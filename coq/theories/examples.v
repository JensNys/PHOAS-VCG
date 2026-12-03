From Stdlib Require Import ZArith.ZArith Strings.String.
From stdpp Require Import options stringmap.

From Phoas Require Import programmingLanguage foas phoas vcGen vcgWellFormed.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* Example programs in the object language. *)
Module Examples.

  (* succ(x) = let one = 1 in x + one *)
  Definition succ : PL.Prog :=
    PL.Fun "succ" "x"
      (PL.Let "one" (PL.Lit 1)
         (PL.Expr (PL.Add (PL.Var "x") (PL.Var "one")))).


  Definition example : Foas.prop :=
  Foas.Forall "x" (Foas.Cond (PL.Cmp SmallerThan (PL.Var "x") (PL.Add (PL.Var "x") (PL.Lit 0)))).

  (* a PHOAS proposition that is generic in the type of logic variables V:
     forall x, x <= x + 1 *)
  Definition phoas_example {V : Set} `{Phoas.LogicalValue V} : Phoas.prop V :=
    Phoas.Forall (fun x => Phoas.Cmp SmallerThanEqual x (Phoas.add x (Phoas.lit 1))).

  (* instantiated with readers it becomes a FOAS proposition *)
  Compute Phoas.phoas_to_foas ∅ phoas_example.

  (* instantiated with values it has a semantics *)
  Example phoas_example_holds : Phoas.semant (V := PL.Value) phoas_example.
  Proof. cbn. intros v. unfold semant_Relop. lia. Qed.
  


  (* forall x, x >= 0 -> succ(x) = result -> result > 0 /\ result > x *)
  Definition succ_contract : Foas.Contract :=
    Foas.MkContract
      "x"        (* quantified variable *)
      (Foas.Cond (PL.Cmp GreaterThanEqual
         (PL.Var "x") (PL.Lit 0)))    (* precondition *)
      succ       (* program *)
      (PL.Var "x") (* argument of the program *)
      "result"   (* name of the result *)
      (* postcondition *)
      (Foas.And
         (Foas.Cond (PL.Cmp GreaterThan (PL.Var "result") (PL.Lit 0)))
         (Foas.Cond (PL.Cmp GreaterThan (PL.Var "result") (PL.Var "x")))).

  (* the verification condition generated for succ_contract:
     forall x, x >= 0 -> x + 1 > 0 /\ x + 1 > x *)
  Compute vcg.vc_foas succ_contract.

  (* the verification condition holds *)
  Example succ_vc : Foas.semant (vcg.vc_foas succ_contract).
  Proof.
  let vc := eval vm_compute in (vcg.vc_foas succ_contract) in
change (Foas.semant vc).
    unfold Foas.semant; cbn. intros arg Hpre;
    rewrite !lookup_insert_eq in *; cbn in *.
     lia.
  Qed.

  (* the argument can be an expression over the quantified variable:
     forall x, x >= 0 -> succ(x + 1) = result -> result > 1 *)
  Definition succ_shifted_contract : Foas.Contract :=
    Foas.MkContract "x"
      (Foas.Cond (PL.Cmp GreaterThanEqual (PL.Var "x") (PL.Lit 0)))
      succ (PL.Add (PL.Var "x") (PL.Lit 1)) "result"
      (Foas.Cond (PL.Cmp GreaterThan (PL.Var "result") (PL.Lit 1))).

  (* forall x, x >= 0 -> x + 1 + 1 > 1 *)
  Compute vcg.vc_foas succ_shifted_contract.

  Example succ_shifted_vc : Foas.semant (vcg.vc_foas succ_shifted_contract).
  Proof.
  let vc := eval vm_compute in (vcg.vc_foas succ_shifted_contract) in
change (Foas.semant vc).
    unfold Foas.semant; cbn. intros arg Hpre;
    rewrite !lookup_insert_eq in *; cbn in *.
     lia.
  Qed.

  (* positive(x) = if x > 0 then x + 1 else 1 *)
  Definition positive : PL.Prog :=
    PL.Fun "positive" "x"
      (PL.If GreaterThan (PL.Var "x") (PL.Lit 0)
         (PL.Expr (PL.Add (PL.Var "x") (PL.Lit 1)))
         (PL.Expr (PL.Lit 1))).

  (* forall x, x >= 0 -> positive(x) = result -> result > 0 *)
  Definition positive_contract : Foas.Contract :=
    Foas.MkContract "x"
      (Foas.Cond (PL.Cmp GreaterThanEqual (PL.Var "x") (PL.Lit 0)))
      positive (PL.Var "x") "result"
      (Foas.Cond (PL.Cmp GreaterThan (PL.Var "result") (PL.Lit 0))).

  (* forall x, x >= 0 -> (x > 0 -> x + 1 > 0) /\ ((x > 0 -> False) -> 1 > 0) *)
  Compute vcg.vc_foas positive_contract.

  Example positive_vc : Foas.semant (vcg.vc_foas positive_contract).
  Proof.
  let vc := eval vm_compute in (vcg.vc_foas positive_contract) in
change (Foas.semant vc).
    unfold Foas.semant; cbn. intros arg Hpre;
    rewrite !lookup_insert_eq in *; cbn in *.
    split; intros; lia.
  Qed.




End Examples.
