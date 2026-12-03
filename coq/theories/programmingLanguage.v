From Stdlib Require Import
  Classes.Morphisms
  NArith.BinNat
  Relations.Relation_Definitions
  ZArith.BinInt.

From Stdlib Require Import ZArith.ZArith Strings.String.
Require Import stdpp.gmap.
From Stdlib Require Import Program.Equality.

From stdpp Require Import options.
From Stdlib Require Import Program.Basics.
Local Open Scope program_scope.
From stdpp Require Import
  gmap mapset option stringmap.

Import EqNotations.
Set Implicit Arguments.
From Stdlib Require Import Logic.FunctionalExtensionality.


Inductive Relop : Set :=
  | Equal
  | GreaterThan
  | SmallerThan
  | GreaterThanEqual
  | SmallerThanEqual.

(* values of the programming language are integers *)
Definition semant_Relop (r:Relop) : Z->Z->Prop :=
    match r with
      |Equal => eq
      |SmallerThan => Z.lt
      |GreaterThan => Z.gt
      |GreaterThanEqual => Z.ge
      |SmallerThanEqual => Z.le
    end.


(* Defines the syntax and semantics for the object language. The semantics is given both by a big step semantics relation and an interpreter.*)
Module PL.
Definition Value := Z.
Inductive Arith : Set :=
  | Lit (n : Value)
  | Var (x : string)
  | Add (a1 a2 : Arith).
(* Value is an alias for Z, so read number literals in Lit as Z *)
Arguments Lit _%_Z.
(* boolean expressions: comparisons of arithmetic expressions *)
Variant Cond : Set :=
  | Cmp (r : Relop) (a1 a2 : Arith).
Inductive Stm : Set :=
  | Expr (a : Arith)
  | Let (var:string) (a : Arith) (body:Stm)
  (* if a1 r a2 then s1 else s2 *)
  | If (r : Relop) (a1 a2 : Arith) (s1 s2 : Stm).
Inductive Prog : Set :=
  | Fun (functionName : string) (param : string) (body : Stm).
  
(* I use big step semantics because it is closer to the interpreter i already have. 
The disadvantage of big step semantics is that it doesn't give a semantics to non-terminating programs. 
Since a contract and it postcondition makes a statement about terminating programs (If a program terminates with result r, {P} program {r.Q} holds). angelic/demonic choice determines whether a contract holds for non-terminating programs by either making the weakest precondition true or false.
therefore in our case i don't think we have a need for a small-step semantics. *)

(* Z_scope only around evalArith: in evalStm, [*] must stay the product type *)
Local Open Scope Z_scope.

(* big step semantics for expressions *)
Inductive evalArith (store : stringmap Value) :
    Arith -> Value -> Prop :=
  | EvalLit n :
      evalArith store (Lit n) n
  | EvalVar x v :
      lookup x store = Some v ->
      evalArith store (Var x) v
  | EvalAdd a b v1 v2 :
      evalArith store a v1 ->
      evalArith store b v2 ->
      evalArith store (Add a b) (v1 + v2).

Local Close Scope Z_scope.

(* big step semantics for statements *)
Inductive evalStm (store : stringmap Value) :
    Stm -> Value * stringmap Value -> Prop :=
  | EvalExpr a v :
      evalArith store a v ->
      evalStm store (Expr a) (v, store)
  | EvalLet x a body v result store' :
      evalArith store a v ->
      evalStm (<[x := v]> store) body (result, store') ->
      evalStm store (Let x a body) (result, delete x store')
  | EvalIfTrue r a1 a2 s1 s2 v1 v2 result :
      evalArith store a1 v1 ->
      evalArith store a2 v2 ->
      semant_Relop r v1 v2 ->
      evalStm store s1 result ->
      evalStm store (If r a1 a2 s1 s2) result
  | EvalIfFalse r a1 a2 s1 s2 v1 v2 result :
      evalArith store a1 v1 ->
      evalArith store a2 v2 ->
      ~ semant_Relop r v1 v2 ->
      evalStm store s2 result ->
      evalStm store (If r a1 a2 s1 s2) result.

(* big step semantics for programs *)
Inductive evalProg : Prog -> Value -> Value -> Prop :=
  | EvalFunc f param body input result store' :
      evalStm {[param := input]} body (result, store') ->
      evalProg (Fun f param body) input result.

Inductive wfarith (Γ : stringset) : Arith -> Prop :=
| WfLit n :
  wfarith Γ (Lit n)
| WfVar x :
  x ∈ Γ ->
  wfarith Γ (Var x)
| WfAdd a1 a2 :
  wfarith Γ a1 ->
  wfarith Γ a2 ->
  wfarith Γ (Add a1 a2).

Variant wfcond (Γ : stringset) : Cond -> Prop :=
| WfCmp r a1 a2 :
  wfarith Γ a1 ->
  wfarith Γ a2 ->
  wfcond Γ (Cmp r a1 a2).



Inductive wfStm (Γ : stringset)  : Stm -> Prop :=
  | WfExpr (a : Arith) :  wfarith Γ a -> wfStm Γ (Expr a)
  | WfLet (var:string) (a : Arith) (body:Stm) : wfarith Γ a -> wfStm (union Γ (singleton var)) body-> wfStm Γ (Let var a body)
  | WfIf (r : Relop) (a1 a2 : Arith) (s1 s2 : Stm) : wfarith Γ a1 -> wfarith Γ a2 -> wfStm Γ s1 -> wfStm Γ s2 -> wfStm Γ (If r a1 a2 s1 s2).


Inductive wfProg : Prog -> Prop :=
  | WfFun name param body: wfStm  (singleton param) body -> wfProg (Fun name param  body ).
  


  (*als ik een store heb en x \in (dom store) -> exists y: some y = lookup x store*)
  Definition contains_implies_lookup (V : Set) (store : stringmap V)  : forall x, x ∈ (dom store) -> {y | lookup x store = Some y}.
  Proof.
intros x H.
  apply elem_of_dom in H.
  (* H : is_Some (store !! x) *)
  unfold is_Some in H.
  (* Now case split on the actual map lookup *)
  destruct (lookup x store) as [y|] eqn:Heq.
  - exists y. reflexivity.
  - exfalso. destruct H as [y Hy]. congruence.
  
  Defined.






  (* interpreter for expressions over values; crashes (None) on unbound variables *)
  Fixpoint interp_arith (store : stringmap Value) (a : Arith) : option Value :=
    match a with
    | Lit n => Some n
    | Var x => store !! x
    | Add l r =>
        match interp_arith store l, interp_arith store r with
        | Some lv, Some rv => Some (Z.add lv rv)
        | _, _ => None
        end
    end.

  (* interpreter for boolean expressions; crashes (None) on unbound variables *)
  Definition interp_cond (store : stringmap Value) (c : Cond) : option Prop :=
    match c with
    | Cmp r a1 a2 =>
        match interp_arith store a1, interp_arith store a2 with
        | Some v1, Some v2 => Some (semant_Relop r v1 v2)
        | _, _ => None
        end
    end.

End PL.
