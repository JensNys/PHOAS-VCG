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
  
  
  Inductive Contract := 
     | MkContract (forallVar : string)
                   (pre : prop) 
                   (prog : PL.Prog) 
                   (arg : PL.Arith) 
                   (resultName: string) 
                   (post : prop).

  


  (*
  running the program with the right precondition will yield a result with the right postcondition.
  varName is the only introduced logic variable: the precondition can mention it,
  and the program is called with the value of arg, an expression over varName.
  *)
  Definition contract_semant (contract : Contract) : Prop :=
  forall varName pre prog arg resultName (post : prop),
    contract = MkContract varName pre prog arg resultName post ->
    forall inp argVal result,
      semant' (insert varName inp empty) pre ->
      PL.evalArith (insert varName inp empty) arg argVal ->
      PL.evalProg prog argVal result ->
      semant' (insert resultName result (insert varName inp empty)) post.

  
    
    
  
    


    

     Set Printing Implicit.
    
  
  
End Foas.
