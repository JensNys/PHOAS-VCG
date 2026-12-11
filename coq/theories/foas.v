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

From Phoas Require Import programmingLanguage.

Module Foas.

 Inductive prop : Set :=
  | T
  | F
  | Implies (l : prop) (r : prop)
  | And (l : prop) (r : prop)
  | Or (l : prop) (r : prop)
  | Forall (x : string) (p :  prop)
  | Exists (x : string) (p :  prop)
  | Cmp (r:Relop) (a b : PL.Arith).

  Definition example : Foas.prop :=
  Forall "x" (Cmp SmallerThan (PL.Var "x") (PL.Add (PL.Var "x") (PL.Lit 0))).
  
    
  Fixpoint semant' (store : stringmap PL.Value) (foasprop : Foas.prop) : Prop :=
    match foasprop with
    | Foas.T => True
    | Foas.F => False
    | Foas.Implies p1 p2 => semant' store p1 -> semant' store p2
    | Foas.And p1 p2 => semant' store p1 /\ semant' store p2
    | Foas.Or p1 p2 => semant' store p1 \/ semant' store p2
    | Foas.Forall x body =>
        forall arg, semant' (insert x arg store) body
    | Foas.Exists x body =>
        exists arg, semant' (insert x arg store) body
    | Foas.Cmp cmp a1 a2 =>
        match PL.interp_arith store a1,
              PL.interp_arith store a2 with
        | Some v1, Some v2 => semant_Relop cmp v1 v2
        | _, _ => False
        end
    end.

  Definition semant (foasprop : Foas.prop) : Prop :=
    semant' empty foasprop.
  
  
  (* a contract, without the function it is about:
     forall forallVar, {pre} _(arg) {resultName. post} *)
  Inductive Contract :=
     | MkContract (forallVar : string)
                   (pre : prop)
                   (arg : PL.Arith)
                   (resultName: string)
                   (post : prop).

  (* the contract of one function: the function satisfies the contract *)
  Inductive FuncContract :=
     | MkFuncContract (func : PL.Func) (contract : Contract).

  (* the contract of a program: the contracts of its functions *)
  Definition ProgContract := list FuncContract.

  Definition contract_func (c : FuncContract) : PL.Func :=
    match c with MkFuncContract func _ => func end.

  (* the program of a program contract: the functions of its contracts *)
  Definition program (cs : ProgContract) : PL.Prog :=
    PL.Program (map contract_func cs).

  (*
  running the function with the right precondition will yield a result with the right postcondition.
  varName is the only introduced logic variable: the precondition can mention it,
  and the function is called with the value of arg, an expression over varName.
  *)
  Definition func_contract_semant (p : PL.Prog) (contract : FuncContract) : Prop :=
  forall func varName pre arg resultName (post : prop),
    contract = MkFuncContract func (MkContract varName pre arg resultName post) ->
    forall inp argVal result,
      semant' (insert varName inp empty) pre ->
      PL.evalArith (insert varName inp empty) arg argVal ->
      PL.evalFunc p func argVal result ->
      semant' (insert resultName result (insert varName inp empty)) post.

  (* every function contract holds for the program of the contracts *)
  Definition prog_contract_semant (cs : ProgContract) : Prop :=
    List.Forall (func_contract_semant (program cs)) cs.

  
    
    
  
    


    

     Set Printing Implicit.
    
  
  
End Foas.
