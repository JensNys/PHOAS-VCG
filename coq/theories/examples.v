From Stdlib Require Import ZArith.ZArith Strings.String.
From stdpp Require Import options stringmap.
From Stdlib Require Import Lists.List.
Import ListNotations.

From Phoas Require Import programmingLanguage foas phoas vcGen vcgWellFormed.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* Example programs in the object language. *)
Module Examples.

  (* succ(x) = let one = 1 in x + one *)
  Definition succ : PL.Func :=
    PL.Fun "succ" "x"
      (PL.Let "one" (PL.Expr (PL.Lit 1))
         (PL.Expr (PL.Add (PL.Var "x") (PL.Var "one")))).


  Definition example : Foas.prop :=
  Foas.Forall "x" (Foas.Cmp SmallerThan (PL.Var "x") (PL.Add (PL.Var "x") (PL.Lit 0))).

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
  Definition succ_contract : Foas.FuncContract :=
    Foas.MkFuncContract
      succ           (* the function *)
      (Foas.MkContract
        "x"          (* quantified variable *)
        (Foas.Cmp GreaterThanEqual
           (PL.Var "x") (PL.Lit 0))     (* precondition *)
        (PL.Var "x") (* argument of the function *)
        "result"     (* name of the result *)
        (* postcondition *)
        (Foas.And
           (Foas.Cmp GreaterThan (PL.Var "result") (PL.Lit 0))
           (Foas.Cmp GreaterThan (PL.Var "result") (PL.Var "x")))).

  (* the verification condition generated for succ_contract:
     forall x, x >= 0 -> x + 1 > 0 /\ x + 1 > x *)
  Compute vcg.vc_foas [succ_contract].

  (* the verification condition holds *)
  Example succ_vc : Foas.semant (vcg.vc_foas [succ_contract]).
  Proof.
  let vc := eval vm_compute in (vcg.vc_foas [succ_contract]) in
change (Foas.semant vc).
    unfold Foas.semant; cbn. split; [| exact I]. intros arg Hpre;
    rewrite !lookup_insert_eq in *; cbn in *.
     lia.
  Qed.

  (* the argument can be an expression over the quantified variable:
     forall x, x >= 0 -> succ(x + 1) = result -> result > 1 *)
  Definition succ_shifted_contract : Foas.FuncContract :=
    Foas.MkFuncContract succ
      (Foas.MkContract "x"
        (Foas.Cmp GreaterThanEqual (PL.Var "x") (PL.Lit 0))
        (PL.Add (PL.Var "x") (PL.Lit 1)) "result"
        (Foas.Cmp GreaterThan (PL.Var "result") (PL.Lit 1))).

  (* forall x, x >= 0 -> x + 1 + 1 > 1 *)
  Compute vcg.vc_foas [succ_shifted_contract].

  Example succ_shifted_vc : Foas.semant (vcg.vc_foas [succ_shifted_contract]).
  Proof.
  let vc := eval vm_compute in (vcg.vc_foas [succ_shifted_contract]) in
change (Foas.semant vc).
    unfold Foas.semant; cbn. split; [| exact I]. intros arg Hpre;
    rewrite !lookup_insert_eq in *; cbn in *.
     lia.
  Qed.

  (* positive(x) = if x > 0 then x + 1 else 1 *)
  Definition positive : PL.Func :=
    PL.Fun "positive" "x"
      (PL.If GreaterThan (PL.Var "x") (PL.Lit 0)
         (PL.Expr (PL.Add (PL.Var "x") (PL.Lit 1)))
         (PL.Expr (PL.Lit 1))).

  (* forall x, x >= 0 -> positive(x) = result -> result > 0 *)
  Definition positive_contract : Foas.FuncContract :=
    Foas.MkFuncContract positive
      (Foas.MkContract "x"
        (Foas.Cmp GreaterThanEqual (PL.Var "x") (PL.Lit 0))
        (PL.Var "x") "result"
        (Foas.Cmp GreaterThan (PL.Var "result") (PL.Lit 0))).

  (* forall x, x >= 0 -> (x > 0 -> x + 1 > 0) /\ ((x > 0 -> False) -> 1 > 0) *)
  Compute vcg.vc_foas [positive_contract].

  Example positive_vc : Foas.semant (vcg.vc_foas [positive_contract]).
  Proof.
  let vc := eval vm_compute in (vcg.vc_foas [positive_contract]) in
change (Foas.semant vc).
    unfold Foas.semant; cbn. split; [| exact I]. intros arg Hpre;
    rewrite !lookup_insert_eq in *; cbn in *.
    split; intros; lia.
  Qed.




  (* ---------------------------------------------------------------- *)
  (* Examples from the Haskell implementation                         *)
  (* ---------------------------------------------------------------- *)
  (* The Rocq language is smaller: functions have one parameter and there
     is no Assign or Seq. So max, modulo and distributive (two or three
     parameters) and the testingScope examples (Assign, Seq) are left out. *)

  (* add_5_to_1_with_var, as a function: f(y) = let x = 5 in x + 1 *)
  Definition add5to1 : PL.Func :=
    PL.Fun "add5to1" "y"
      (PL.Let "x" (PL.Expr (PL.Lit 5))
         (PL.Expr (PL.Add (PL.Var "x") (PL.Lit 1)))).

  (* forall y, add5to1(y) = result -> result = 6 *)
  Definition add5to1_contract : Foas.FuncContract :=
    Foas.MkFuncContract add5to1
      (Foas.MkContract "y" Foas.T (PL.Var "y") "result"
        (Foas.Cmp Equal (PL.Var "result") (PL.Lit 6))).

  Compute vcg.vc_foas [add5to1_contract].

  Example add5to1_vc : Foas.semant (vcg.vc_foas [add5to1_contract]).
  Proof.
    let vc := eval vm_compute in (vcg.vc_foas [add5to1_contract]) in
    change (Foas.semant vc).
    unfold Foas.semant; cbn. split; [| exact I]. intros y _. reflexivity.
  Qed.

  (* absoluteValue: abs(x) = if x < 0 then 0 - x else x *)
  Definition absoluteValue : PL.Func :=
    PL.Fun "abs" "x"
      (PL.If SmallerThan (PL.Var "x") (PL.Lit 0)
         (PL.Expr (PL.Sub (PL.Lit 0) (PL.Var "x")))
         (PL.Expr (PL.Var "x"))).

  (* forall x, abs(x) = result -> result >= 0 /\ result >= x *)
  Definition absoluteValue_contract : Foas.FuncContract :=
    Foas.MkFuncContract absoluteValue
      (Foas.MkContract "x" Foas.T (PL.Var "x") "result"
        (Foas.And
           (Foas.Cmp GreaterThanEqual (PL.Var "result") (PL.Lit 0))
           (Foas.Cmp GreaterThanEqual (PL.Var "result") (PL.Var "x")))).

  Compute vcg.vc_foas [absoluteValue_contract].

  (* look up the logic variables in the store of the FOAS semantics *)
  Local Ltac simpl_store :=
    repeat first [ rewrite lookup_insert_eq in *
                 | rewrite lookup_insert_ne in * by congruence ];
    cbn in *.

  Example absoluteValue_vc : Foas.semant (vcg.vc_foas [absoluteValue_contract]).
  Proof.
    let vc := eval vm_compute in (vcg.vc_foas [absoluteValue_contract]) in
    change (Foas.semant vc).
    unfold Foas.semant; cbn. split; [| exact I]. unfold semant_Relop. intros n _. simpl_store.
    split; intros H; simpl_store; lia.
  Qed.

  (* square(x) = x * x *)
  Definition square : PL.Func :=
    PL.Fun "square" "x" (PL.Expr (PL.Mul (PL.Var "x") (PL.Var "x"))).

  (* forall x, square(x) = result -> result = x * x *)
  Definition square_contract : Foas.FuncContract :=
    Foas.MkFuncContract square
      (Foas.MkContract "x" Foas.T (PL.Var "x") "result"
        (Foas.Cmp Equal (PL.Var "result") (PL.Mul (PL.Var "x") (PL.Var "x")))).

  (* forall x, True -> x * x = x * x *)
  Compute vcg.vc_foas [square_contract].

  Example square_vc : Foas.semant (vcg.vc_foas [square_contract]).
  Proof.
    let vc := eval vm_compute in (vcg.vc_foas [square_contract]) in
    change (Foas.semant vc).
    unfold Foas.semant; cbn. split; [| exact I]. unfold semant_Relop. intros n _. simpl_store.
    reflexivity.
  Qed.

  (* mySum: sum(x) = if 0 = x then 0 else let r = sum(x - 1) in x + r *)
  Definition mySum : PL.Func :=
    PL.Fun "sum" "x"
      (PL.If Equal (PL.Lit 0) (PL.Var "x")
         (PL.Expr (PL.Lit 0))
         (PL.Let "recursive_result" (PL.Call "sum" (PL.Sub (PL.Var "x") (PL.Lit 1)))
            (PL.Expr (PL.Add (PL.Var "x") (PL.Var "recursive_result"))))).

  (* forall in, in >= 0 -> sum(in) = result -> 2 * result = in * (in + 1) *)
  Definition mySum_contract : Foas.FuncContract :=
    Foas.MkFuncContract mySum
      (Foas.MkContract "in"
        (Foas.Cmp GreaterThanEqual (PL.Var "in") (PL.Lit 0))
        (PL.Var "in") "result"
        (Foas.Cmp Equal
           (PL.Mul (PL.Lit 2) (PL.Var "result"))
           (PL.Mul (PL.Var "in") (PL.Add (PL.Var "in") (PL.Lit 1))))).

  (* the recursive call asserts the precondition for in - 1 and assumes
     the postcondition for its result *)
  Compute vcg.vc_foas [mySum_contract].

  (* the postcondition is nonlinear, so nia instead of lia *)
  Example mySum_vc : Foas.semant (vcg.vc_foas [mySum_contract]).
  Proof.
    let vc := eval vm_compute in (vcg.vc_foas [mySum_contract]) in
    change (Foas.semant vc).
    unfold Foas.semant; cbn. split; [| exact I]. unfold semant_Relop. intros n Hn. simpl_store. split.
    - intros H0. simpl_store. nia.
    - intros Hneq. exists (n - 1). simpl_store.
      split; [reflexivity |]. split; [lia |].
      intros r Hr. simpl_store. nia.
  Qed.

  (* a contract that does not hold: sum(1) = 1, but 1 * (1 + 2) = 3 *)
  Definition mySum_wrong_contract : Foas.FuncContract :=
    Foas.MkFuncContract mySum
      (Foas.MkContract "in"
        (Foas.Cmp GreaterThanEqual (PL.Var "in") (PL.Lit 0))
        (PL.Var "in") "result"
        (Foas.Cmp Equal
           (PL.Mul (PL.Lit 2) (PL.Var "result"))
           (PL.Mul (PL.Var "in") (PL.Add (PL.Var "in") (PL.Lit 2))))).

  (* infiniteProg: infinite(x) = infinite(x) *)
  Definition infiniteProg : PL.Func :=
    PL.Fun "infinite" "x" (PL.Call "infinite" (PL.Var "x")).

  (* contracts are partial correctness: infinite never returns, so any
     postcondition holds, even F *)
  Definition infinite_contract1 : Foas.FuncContract :=
    Foas.MkFuncContract infiniteProg
      (Foas.MkContract "x" Foas.T (PL.Var "x") "result"
        (Foas.Cmp Equal (PL.Var "result") (PL.Lit 1))).

  Definition infinite_contract2 : Foas.FuncContract :=
    Foas.MkFuncContract infiniteProg
      (Foas.MkContract "x" Foas.T (PL.Var "x") "result" Foas.F).

  Compute vcg.vc_foas [infinite_contract2].

  Example infinite_vc2 : Foas.semant (vcg.vc_foas [infinite_contract2]).
  Proof.
    let vc := eval vm_compute in (vcg.vc_foas [infinite_contract2]) in
    change (Foas.semant vc).
    unfold Foas.semant; cbn. split; [| exact I]. unfold semant_Relop. intros x _.
    exists x. repeat split. intros r Hr. exact Hr.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Programs with more than one function                             *)
  (* ---------------------------------------------------------------- *)

  (* double(x) = x + x *)
  Definition double : PL.Func :=
    PL.Fun "double" "x" (PL.Expr (PL.Add (PL.Var "x") (PL.Var "x"))).

  (* quadruple(x) = let y = double(x) in double(y) *)
  Definition quadruple : PL.Func :=
    PL.Fun "quadruple" "x"
      (PL.Let "y" (PL.Call "double" (PL.Var "x"))
         (PL.Call "double" (PL.Var "y"))).

  (* forall x, double(x) = result -> result = 2 * x *)
  Definition double_contract : Foas.FuncContract :=
    Foas.MkFuncContract double
      (Foas.MkContract "x" Foas.T (PL.Var "x") "result"
        (Foas.Cmp Equal (PL.Var "result") (PL.Mul (PL.Lit 2) (PL.Var "x")))).

  (* forall x, quadruple(x) = result -> result = 4 * x *)
  Definition quadruple_contract : Foas.FuncContract :=
    Foas.MkFuncContract quadruple
      (Foas.MkContract "x" Foas.T (PL.Var "x") "result"
        (Foas.Cmp Equal (PL.Var "result") (PL.Mul (PL.Lit 4) (PL.Var "x")))).

  (* the program contract: the calls in quadruple use the contract of double *)
  Definition quadruple_program_contract : Foas.ProgContract :=
    [double_contract; quadruple_contract].

  Compute vcg.vc_foas quadruple_program_contract.

  Example quadruple_vc : Foas.semant (vcg.vc_foas quadruple_program_contract).
  Proof.
    let vc := eval vm_compute in (vcg.vc_foas quadruple_program_contract) in
    change (Foas.semant vc).
    unfold Foas.semant; cbn. unfold semant_Relop. split; [| split; [| exact I]].
    - (* double *)
      intros n _. simpl_store. lia.
    - (* quadruple: both calls use the contract of double *)
      intros n _. exists n. simpl_store. split; [reflexivity |]. split; [exact I |].
      intros y Hy. simpl_store. exists y. simpl_store. split; [reflexivity |]. split; [exact I |].
      intros r Hr. simpl_store. lia.
  Qed.

  (* mutual recursion:
     isEven(x) = if x = 0 then 1 else isOdd(x - 1)
     isOdd(x)  = if x = 0 then 0 else isEven(x - 1) *)
  Definition isEven : PL.Func :=
    PL.Fun "isEven" "x"
      (PL.If Equal (PL.Var "x") (PL.Lit 0)
         (PL.Expr (PL.Lit 1))
         (PL.Call "isOdd" (PL.Sub (PL.Var "x") (PL.Lit 1)))).

  Definition isOdd : PL.Func :=
    PL.Fun "isOdd" "x"
      (PL.If Equal (PL.Var "x") (PL.Lit 0)
         (PL.Expr (PL.Lit 0))
         (PL.Call "isEven" (PL.Sub (PL.Var "x") (PL.Lit 1)))).

  (* forall x, x >= 0 -> f(x) = result -> 0 <= result /\ result <= 1 *)
  Definition boolean_contract (func : PL.Func) : Foas.FuncContract :=
    Foas.MkFuncContract func
      (Foas.MkContract "x" (Foas.Cmp GreaterThanEqual (PL.Var "x") (PL.Lit 0))
        (PL.Var "x") "result"
        (Foas.And
           (Foas.Cmp SmallerThanEqual (PL.Lit 0) (PL.Var "result"))
           (Foas.Cmp SmallerThanEqual (PL.Var "result") (PL.Lit 1)))).

  Definition even_odd_contract : Foas.ProgContract :=
    [boolean_contract isEven; boolean_contract isOdd].

  Compute vcg.vc_foas even_odd_contract.

  Example even_odd_vc : Foas.semant (vcg.vc_foas even_odd_contract).
  Proof.
    let vc := eval vm_compute in (vcg.vc_foas even_odd_contract) in
    change (Foas.semant vc).
    unfold Foas.semant; cbn. unfold semant_Relop. split; [| split; [| exact I]].
    all: intros n Hn; simpl_store; split; intros Hcond; simpl_store; [lia |].
    all: exists (n - 1); simpl_store; split; [reflexivity |]; split; [lia |].
    all: intros r Hr; simpl_store; lia.
  Qed.

  (* main(x) = let s = sum(x) in let q = square(x) in q - s
     mySum and square have their contracts from above *)
  Definition main : PL.Func :=
    PL.Fun "main" "x"
      (PL.Let "s" (PL.Call "sum" (PL.Var "x"))
         (PL.Let "q" (PL.Call "square" (PL.Var "x"))
            (PL.Expr (PL.Sub (PL.Var "q") (PL.Var "s"))))).

  (* forall x, x > 0 -> main(x) = result -> result >= 0
     this holds because x * x - x * (x + 1) / 2 = x * (x - 1) / 2 *)
  Definition main_contract : Foas.FuncContract :=
    Foas.MkFuncContract main
      (Foas.MkContract "x" (Foas.Cmp GreaterThan (PL.Var "x") (PL.Lit 0))
        (PL.Var "x") "result"
        (Foas.Cmp GreaterThanEqual (PL.Var "result") (PL.Lit 0))).

  Definition main_program_contract : Foas.ProgContract :=
    [main_contract; mySum_contract; square_contract].

  Compute vcg.vc_foas main_program_contract.

  Example main_vc : Foas.semant (vcg.vc_foas main_program_contract).
  Proof.
    let vc := eval vm_compute in (vcg.vc_foas main_program_contract) in
    change (Foas.semant vc).
    unfold Foas.semant; cbn. unfold semant_Relop. split; [| split; [| split; [| exact I]]].
    - (* main: the calls use the contracts of mySum and square *)
      intros n Hn. simpl_store. exists n. simpl_store. split; [reflexivity |]. split; [lia |].
      intros s Hs. simpl_store. exists n. simpl_store. split; [reflexivity |]. split; [exact I |].
      intros q Hq. simpl_store. nia.
    - (* mySum, as in mySum_vc *)
      intros n Hn. simpl_store. split.
      + intros H0. simpl_store. nia.
      + intros Hneq. exists (n - 1). simpl_store.
        split; [reflexivity |]. split; [lia |].
        intros r Hr. simpl_store. nia.
    - (* square *)
      intros n _. simpl_store. reflexivity.
  Qed.

End Examples.
