From Stdlib Require Import ZArith.ZArith Strings.String Strings.Ascii.
From stdpp Require Import pretty.

From Phoas Require Import programmingLanguage foas.

(* Export of FOAS propositions to the SMT-LIB format (version 2.6), so that
   the verification conditions can be checked by an SMT solver.

   Values of the programming language are integers, so every variable gets
   the SMT-LIB sort Int and the logic is LIA (linear integer arithmetic with
   quantifiers).

   The export is meant for closed propositions (Foas_wf.WfProp ∅ p), which is
   what the verification condition generator produces (wf_vc_foas). A free
   variable would make the SMT-LIB script ill-formed: the solver reports an
   unknown symbol. *)

Module Smtlib.

  Local Open Scope string_scope.

  Definition newline : string := String (ascii_of_nat 10) EmptyString.

  (* SMT-LIB has no negative literals: -5 is written (- 5) *)
  Definition z_to_smtlib (n : Z) : string :=
    if (n <? 0)%Z then "(- " ++ pretty (Z.opp n) ++ ")" else pretty n.

  (* variables are written as quoted symbols |x|, so that any name without
     '|' or '\' is a valid SMT-LIB symbol *)
  Definition var_to_smtlib (x : string) : string := "|" ++ x ++ "|".

  Fixpoint arith_to_smtlib (a : PL.Arith) : string :=
    match a with
    | PL.Lit n => z_to_smtlib n
    | PL.Var x => var_to_smtlib x
    | PL.Add a1 a2 => "(+ " ++ arith_to_smtlib a1 ++ " " ++ arith_to_smtlib a2 ++ ")"
    | PL.Sub a1 a2 => "(- " ++ arith_to_smtlib a1 ++ " " ++ arith_to_smtlib a2 ++ ")"
    | PL.Mul a1 a2 => "(* " ++ arith_to_smtlib a1 ++ " " ++ arith_to_smtlib a2 ++ ")"
    end.

  Definition relop_to_smtlib (r : Relop) : string :=
    match r with
    | Equal => "="
    | GreaterThan => ">"
    | SmallerThan => "<"
    | GreaterThanEqual => ">="
    | SmallerThanEqual => "<="
    end.

  Fixpoint prop_to_smtlib (p : Foas.prop) : string :=
    match p with
    | Foas.T => "true"
    | Foas.F => "false"
    | Foas.Implies l r => "(=> " ++ prop_to_smtlib l ++ " " ++ prop_to_smtlib r ++ ")"
    | Foas.And l r => "(and " ++ prop_to_smtlib l ++ " " ++ prop_to_smtlib r ++ ")"
    | Foas.Or l r => "(or " ++ prop_to_smtlib l ++ " " ++ prop_to_smtlib r ++ ")"
    | Foas.Forall x body => "(forall ((" ++ var_to_smtlib x ++ " Int)) " ++ prop_to_smtlib body ++ ")"
    | Foas.Exists x body => "(exists ((" ++ var_to_smtlib x ++ " Int)) " ++ prop_to_smtlib body ++ ")"
    | Foas.Cmp r a b => "(" ++ relop_to_smtlib r ++ " " ++ arith_to_smtlib a ++ " " ++ arith_to_smtlib b ++ ")"
    end.

  (* For a closed proposition the model has nothing left to choose (the
     domain and the arithmetic are fixed by NIA), so p is satisfiable exactly
     when it holds: "sat" means p holds, "unsat" means it does not. *)
  Definition validity_script (p : Foas.prop) : string :=
    "(set-logic NIA)" ++ newline ++
    "(assert " ++ prop_to_smtlib p ++ ")" ++ newline ++
    "(check-sat)" ++ newline ++
    "(exit)" ++ newline.

End Smtlib.
