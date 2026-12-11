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
  | Add (a1 a2 : Arith)
  | Sub (a1 a2 : Arith)
  | Mul (a1 a2 : Arith).
(* Value is an alias for Z, so read number literals in Lit as Z *)
Arguments Lit _%_Z.
Inductive Stm : Set :=
  | Expr (a : Arith)
  | Let (var:string) (a : Stm) (body:Stm)
  (* if a1 r a2 then s1 else s2 *)
  | If (r : Relop) (a1 a2 : Arith) (s1 s2 : Stm)
  | Call (name : string) (arg : Arith).

Inductive Func : Set :=
  | Fun (functionName : string) (param : string) (body : Stm).

Definition funcName (func : Func) : string :=
  match func with Fun functionName _ _ => functionName end.

Inductive Prog : Set :=
  | Program (functions : list Func).

(* the first function in the list with the given name, None if there is none *)
Fixpoint lookupFuncList (functions : list Func) (name : string) : option Func :=
  match functions with
  | nil => None
  | cons (Fun functionName _ _ as func) rest =>
      if decide (functionName = name) then Some func else lookupFuncList rest name
  end.

Definition lookupFunc (prog : Prog) (name : string) : option Func :=
  match prog with
  | Program functions => lookupFuncList functions name
  end.

  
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
      evalArith store (Add a b) (v1 + v2)
  | EvalSub a b v1 v2 :
      evalArith store a v1 ->
      evalArith store b v2 ->
      evalArith store (Sub a b) (v1 - v2)
  | EvalMul a b v1 v2 :
      evalArith store a v1 ->
      evalArith store b v2 ->
      evalArith store (Mul a b) (v1 * v2).

Local Close Scope Z_scope.

(* big step semantics for statements *)
Inductive evalStm (p : Prog) (store : stringmap Value) :
    Stm -> Value * stringmap Value -> Prop :=
  | EvalExpr a v :
      evalArith store a v ->
      evalStm p store (Expr a) (v, store)
  | EvalLet x s body v result store1 store2 :
      evalStm p store s (v,store1) ->
      evalStm p (<[x := v]> store1) body (result, store2) ->
      evalStm p store (Let x s body) (result, delete x store2)
  | EvalIfTrue r a1 a2 s1 s2 v1 v2 result :
      evalArith store a1 v1 ->
      evalArith store a2 v2 ->
      semant_Relop r v1 v2 ->
      evalStm p store s1 result ->
      evalStm p store (If r a1 a2 s1 s2) result
  | EvalIfFalse r a1 a2 s1 s2 v1 v2 result :
      evalArith store a1 v1 ->
      evalArith store a2 v2 ->
      ~ semant_Relop r v1 v2 ->
      evalStm p store s2 result ->
      evalStm p store (If r a1 a2 s1 s2) result
  | EvalCall f param body arg v result store':
      lookupFunc p f = Some (Fun f param body) ->
      evalArith store arg v ->
      evalStm p {[param := v]} body (result, store') ->
      evalStm p store (Call f arg) (result, store).

(* big step semantics for programs *)
Inductive evalFunc (p : Prog) : Func -> Value -> Value -> Prop :=
  | EvalFunc f param body input result store' :
      evalStm p {[param := input]} body (result, store') ->
      evalFunc p (Fun f param body) input result.

Inductive evalProg (p : Prog) (s:string) :  Value -> Value -> Prop :=
  | EvalProg inp outp f: 
          lookupFunc p s = Some f ->
          evalFunc p f inp outp ->
          evalProg p s inp outp.

Inductive wfarith (Γ : stringset) : Arith -> Prop :=
| WfLit n :
  wfarith Γ (Lit n)
| WfVar x :
  x ∈ Γ ->
  wfarith Γ (Var x)
| WfAdd a1 a2 :
  wfarith Γ a1 ->
  wfarith Γ a2 ->
  wfarith Γ (Add a1 a2)
| WfSub a1 a2 :
  wfarith Γ a1 ->
  wfarith Γ a2 ->
  wfarith Γ (Sub a1 a2)
| WfMul a1 a2 :
  wfarith Γ a1 ->
  wfarith Γ a2 ->
  wfarith Γ (Mul a1 a2).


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
    | Sub l r =>
        match interp_arith store l, interp_arith store r with
        | Some lv, Some rv => Some (Z.sub lv rv)
        | _, _ => None
        end
    | Mul l r =>
        match interp_arith store l, interp_arith store r with
        | Some lv, Some rv => Some (Z.mul lv rv)
        | _, _ => None
        end
    end.

End PL.
