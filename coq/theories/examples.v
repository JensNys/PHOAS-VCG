From Stdlib Require Import ZArith.ZArith Strings.String.
From stdpp Require Import options stringmap.
From Stdlib Require Import Lists.List.
Import ListNotations.

From Phoas Require Import programmingLanguage foas phoas vcGen vcgWellFormed.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* Example programs in the object language. *)
Module Examples.

  

  Definition example : Foas.prop :=
  Foas.Forall "x" (Foas.Cmp SmallerThan (PL.Var "x") (PL.Add (PL.Var "x") (PL.Lit 0))).

  (* a PHOAS proposition that is generic in the type of logic variables V:
     forall x, x <= x + 1 *)
  Definition phoas_example {V : Set} `{Phoas.LogicalValue V} : Phoas.prop V :=
    Phoas.Forall (fun x => Phoas.Cmp SmallerThanEqual x (Phoas.add x (Phoas.lit 1))).


  (* ---------------------------------------------------------------- *)
  (* succ                                                             *)
  (* ---------------------------------------------------------------- *)

  (* succ(x) = let one = 1 in x + one *)
    Definition succ : PL.Func :=
      PL.Fun "succ" "x"
        (PL.Let "one" (PL.Expr (PL.Lit 1))
          (PL.Expr (PL.Add (PL.Var "x") (PL.Var "one")))).


  (* look up the logic variables in the store of the FOAS semantics *)
  Local Ltac simpl_store :=
    repeat first [ rewrite lookup_insert_eq in *
                 | rewrite lookup_insert_ne in * by congruence ];
    cbn in *.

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
    unfold Foas.semant; cbn. split; [| exact I]. intros arg Hpre. simpl_store.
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
    unfold Foas.semant; cbn. split; [| exact I]. intros arg Hpre. simpl_store.
     lia.
  Qed.


  (* ---------------------------------------------------------------- *)
  (* absolute value                                                   *)
  (* ---------------------------------------------------------------- *)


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

  

  Example absoluteValue_vc : Foas.semant (vcg.vc_foas [absoluteValue_contract]).
  Proof.
    let vc := eval vm_compute in (vcg.vc_foas [absoluteValue_contract]) in
    change (Foas.semant vc).
    unfold Foas.semant; cbn. split; [| exact I]. unfold semant_Relop. intros n _. simpl_store.
    split; intros H; simpl_store; lia.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* square                                                           *)
  (* ---------------------------------------------------------------- *)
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

  (* ---------------------------------------------------------------- *)
  (* sum.                                                             *)
  (* ---------------------------------------------------------------- *)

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

  (* mySum2: the same as mySum, but the recursive call calls mySum:
     sum2(x) = if 0 = x then 0 else let r = sum(x - 1) in x + r *)
  Definition mySum2 : PL.Func :=
    PL.Fun "sum2" "x"
      (PL.If Equal (PL.Lit 0) (PL.Var "x")
         (PL.Expr (PL.Lit 0))
         (PL.Let "recursive_result" (PL.Call "sum" (PL.Sub (PL.Var "x") (PL.Lit 1)))
            (PL.Expr (PL.Add (PL.Var "x") (PL.Var "recursive_result"))))).

  (* the normal contract for sum2:
     forall in, in >= 0 -> sum2(in) = result -> 2 * result = in * (in + 1) *)
  Definition mySum2_contract : Foas.FuncContract :=
    Foas.MkFuncContract mySum2
      (Foas.MkContract "in"
        (Foas.Cmp GreaterThanEqual (PL.Var "in") (PL.Lit 0))
        (PL.Var "in") "result"
        (Foas.Cmp Equal
           (PL.Mul (PL.Lit 2) (PL.Var "result"))
           (PL.Mul (PL.Var "in") (PL.Add (PL.Var "in") (PL.Lit 1))))).

  (* a trivial contract for sum: forall in, True -> sum(in) = result -> True *)
  Definition mySum_trivial_contract : Foas.FuncContract :=
    Foas.MkFuncContract mySum
      (Foas.MkContract "in" Foas.T (PL.Var "in") "result" Foas.T).

  Definition mySum2_program_contract : Foas.ProgContract :=
    [mySum2_contract; mySum_trivial_contract].

  (* the call in sum2 only knows the trivial contract of sum, so nothing is
     known about its result r, and 2 * (in + r) = in * (in + 1) cannot be
     proven. The contract of sum2 still holds at runtime: the VCG is
     incomplete, because it only uses the contracts of called functions. *)
  Compute vcg.vc_foas mySum2_program_contract.

  (* the verification condition is false: take in = 1 and r = 5 *)
  Example mySum2_vc_false : ~ Foas.semant (vcg.vc_foas mySum2_program_contract).
  Proof.
    let vc := eval vm_compute in (vcg.vc_foas mySum2_program_contract) in
    change (~ Foas.semant vc).
    unfold Foas.semant; cbn. unfold semant_Relop. intros [Hsum2 _].
    specialize (Hsum2 1 ltac:(simpl_store; lia)). simpl_store.
    destruct Hsum2 as [_ Hrec].
    destruct (Hrec ltac:(lia)) as [v [Hv [_ Hpost]]]. simpl_store.
    specialize (Hpost 5 I). simpl_store. lia.
  Qed.


  (* ---------------------------------------------------------------- *)
  (* infinite programs                                                *)
  (* ---------------------------------------------------------------- *)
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


  (* ---------------------------------------------------------------- *)
  (* even/odd                                                         *)
  (* ---------------------------------------------------------------- *)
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

  (* isEven returns 1 on even arguments:
     forall x, x >= 0 -> isEven(2 * x) = result -> result = 1 *)
  Definition correct_contract_even (func : PL.Func) : Foas.FuncContract :=
    Foas.MkFuncContract func
      (Foas.MkContract "x" (Foas.Cmp GreaterThanEqual (PL.Var "x") (PL.Lit 0))
        (PL.Mul (PL.Lit 2) (PL.Var "x")) "result"
        (Foas.Cmp Equal (PL.Var "result") (PL.Lit 1))).

  (* isOdd returns 1 on odd arguments:
     forall x, x >= 0 -> isOdd(2 * x + 1) = result -> result = 1 *)
  Definition correct_contract_odd (func : PL.Func) : Foas.FuncContract :=
    Foas.MkFuncContract func
      (Foas.MkContract "x" (Foas.Cmp GreaterThanEqual (PL.Var "x") (PL.Lit 0))
        (PL.Add (PL.Mul (PL.Lit 2) (PL.Var "x")) (PL.Lit 1)) "result"
        (Foas.Cmp Equal (PL.Var "result") (PL.Lit 1))).

  Definition even_odd_boolean_contract : Foas.ProgContract :=
    [boolean_contract isEven; boolean_contract isOdd].

  Compute vcg.vc_foas even_odd_boolean_contract.

  Example even_odd_boolean_vc : Foas.semant (vcg.vc_foas even_odd_boolean_contract).
  Proof.
    let vc := eval vm_compute in (vcg.vc_foas even_odd_boolean_contract) in
    change (Foas.semant vc).
    unfold Foas.semant; cbn. unfold semant_Relop. split; [| split; [| exact I]].
    all: intros n Hn; simpl_store; split; intros Hcond; simpl_store; [lia |].
    all: exists (n - 1); simpl_store; split; [reflexivity |]; split; [lia |].
    all: intros r Hr; simpl_store; lia.
  Qed.

  (* the contracts only speak about the arguments 2 * x and 2 * x + 1. The
     call isOdd(2 * x - 1) in isEven uses the contract of isOdd with x - 1 as
     its logic variable, because 2 * (x - 1) + 1 = 2 * x - 1. In the same way
     the call isEven(2 * x) in isOdd uses x. *)
  Definition even_odd_correct_contract : Foas.ProgContract :=
    [correct_contract_even isEven; correct_contract_odd isOdd].

  Compute vcg.vc_foas even_odd_correct_contract.

  Example even_odd_correct_vc : Foas.semant (vcg.vc_foas even_odd_correct_contract).
  Proof.
    let vc := eval vm_compute in (vcg.vc_foas even_odd_correct_contract) in
    change (Foas.semant vc).
    unfold Foas.semant; cbn. unfold semant_Relop. split; [| split; [| exact I]].
    - (* isEven(2 * n) *)
      intros n Hn; simpl_store; split; intros Hcond; simpl_store; [lia |].
      exists (n - 1); simpl_store; split; [lia |]; split; [lia |].
      intros r Hr; simpl_store; lia.
    - (* isOdd(2 * n + 1): the argument is never 0 *)
      intros n Hn; simpl_store; split; intros Hcond; simpl_store; [lia |].
      exists n; simpl_store; split; [lia |]; split; [lia |].
      intros r Hr; simpl_store; lia.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* main: square(x) >= sum(x)                                        *)
  (* ---------------------------------------------------------------- *)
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
