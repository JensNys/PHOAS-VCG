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

From Phoas Require Import programmingLanguage foas.




(* introduces phoas propositions, their semantics and how to translate them from and to foas.*)
Module Phoas.

  



Inductive prop (A : Set) : Set :=
  | T
  | F
  | Implies (l : prop A) (r : prop A)
  | And (l : prop A) (r : prop A)
  | Or (l : prop A) (r : prop A)
  | Forall (f : A ->  prop A)
  | Exists (f : A ->  prop A)
  | Cmp (r:Relop) (a : A) (b:A).


  (* the operations of the language that the VC generator needs on logic variables *)
  Class LogicalValue (V: Set) :=
  {
  lit : PL.Value -> V;
  add : V -> V -> V;
  sub : V -> V -> V;
  mul : V -> V -> V
  }.

  (* comparison of logic variables; only needed to give a semantics to PHOAS propositions *)
  Class LogicalComparison (V: Set) :=
  {
  cmp : Relop -> V -> V -> Prop
  }.

  #[global] Instance valueLogicalValue : LogicalValue (PL.Value) :=
  {
  lit := id;
  add := Z.add;
  sub := Z.sub;
  mul := Z.mul
  }.

  #[global] Instance valueLogicalComparison : LogicalComparison (PL.Value) :=
  {
  cmp := semant_Relop
  }.

  Fixpoint interp_to_va_default (V : Set) (VA: LogicalValue V) (a : PL.Arith) (store:stringmap V)  : V :=
    match a with
      |PL.Lit n => lit n
      
      |PL.Var x => match (lookup x store) with
                                          | None => lit 0%Z
                                          | Some v => v
                                       end

      | PL.Add l r=> add (interp_to_va_default VA l store) (interp_to_va_default VA r store)
      | PL.Sub l r=> sub (interp_to_va_default VA l store) (interp_to_va_default VA r store)
      | PL.Mul l r=> mul (interp_to_va_default VA l store) (interp_to_va_default VA r store)
    end.
    
    Fixpoint interp_to_va_crash (V : Set) (VA: LogicalValue V) (a : PL.Arith) (store:stringmap V) : option V :=
    match a with
    | PL.Lit n => Some (lit n)
    | PL.Var x => lookup x store
    | PL.Add l r =>
        match interp_to_va_crash VA l store with
        | None => None
        | Some lv =>
            match interp_to_va_crash VA r store with
            | None => None
            | Some rv => Some (add lv rv)
            end
        end
    | PL.Sub l r =>
        match interp_to_va_crash VA l store with
        | None => None
        | Some lv =>
            match interp_to_va_crash VA r store with
            | None => None
            | Some rv => Some (sub lv rv)
            end
        end
    | PL.Mul l r =>
        match interp_to_va_crash VA l store with
        | None => None
        | Some lv =>
            match interp_to_va_crash VA r store with
            | None => None
            | Some rv => Some (mul lv rv)
            end
        end
    end.

  #[global] Instance arithLogicalValue : LogicalValue PL.Arith :=
  {
  lit := PL.Lit;
  add := PL.Add;
  sub := PL.Sub;
  mul := PL.Mul
  }.




  Definition phoas_example {V : Set} `{Phoas.LogicalValue V} : Phoas.prop V :=
  Forall (fun x => Cmp SmallerThanEqual x (add x (lit 1%Z))).
  
  (* The semantics of a PHOAS proposition over any type of logic variables V:
     a quantifier ranges over values, which are injected into V with [lit],
     and comparisons use [cmp] of the [LogicalComparison] instance. *)
  Fixpoint semant {V : Set} {VA : Phoas.LogicalValue V} {VC : Phoas.LogicalComparison V}
    (p : Phoas.prop V) : Prop :=
    match p with
    | Phoas.T _ => True
    | Phoas.F _ => False
    | Phoas.Implies l r => forall _: (semant l), (semant r)
    | Phoas.And l r => and (semant l) (semant r)
    | Phoas.Or l r => or (semant l) (semant r)
    | Phoas.Forall f =>   forall v : PL.Value, (semant (f (Phoas.lit v)))
    | Phoas.Exists f =>   exists v : PL.Value, (semant (f (Phoas.lit v)))
    | Phoas.Cmp r a b => Phoas.cmp r a b
    end.
  
  

  
    Fixpoint foas_to_phoas (V:Set) (VA: Phoas.LogicalValue V) (foasprop : Foas.prop) (store : stringmap V)  : prop V :=
    match foasprop with
    |Foas.T => T V
    |Foas.F => F V
    |Foas.Implies H1 H2 => Implies (foas_to_phoas VA H1 store) (foas_to_phoas VA H2 store)
    |Foas.And H1 H2=> And (foas_to_phoas VA H1 store) (foas_to_phoas VA H2 store)
    |Foas.Or H1 H2=> Or (foas_to_phoas VA H1 store) (foas_to_phoas VA H2 store)
    |@Foas.Forall x body  => 
        Forall (fun arg => @foas_to_phoas V VA body (insert x arg store))
    |@Foas.Exists x body  =>
        Exists (fun arg => @foas_to_phoas V VA body (insert x arg store))
    |Foas.Cmp cmp l r => Cmp cmp (Phoas.interp_to_va_default VA l store) (Phoas.interp_to_va_default VA r store)
    end. 
     

  (* A PHOAS contract: logic variables are introduced with ForallC, and a Hoare
     triple {pre} f(arg) {result. post result} states the specification of a
     call of the function with argument arg. *)
  Inductive Contract (V : Set) : Set :=
    | ForallC (f : V -> Contract V)
    | HoareTriple (pre : prop V) (arg : V) (post : V -> prop V).

  (* The contract of a function. The function is kept outside of the binders of
     the contract, so that the contract of a call can be found by name. *)
  Inductive FuncContract (V : Set) : Set :=
    | MkFuncContract (func : PL.Func) (contract : Contract V).

  (* the contract of a program: the contracts of its functions *)
  Definition ProgContract (V : Set) : Set := list (FuncContract V).

  (* the PHOAS contract of a FOAS contract: the logic variable and the result
     become PHOAS variables, and the argument is evaluated in the store of the
     logic variable *)
  Definition foas_contract_to_phoas_contract (V : Set) (VA : Phoas.LogicalValue V)
    (c : Foas.Contract) : Contract V :=
    match c with
    | Foas.MkContract forallVar pre arg result post =>
        ForallC (fun v =>
          HoareTriple (foas_to_phoas VA pre {[ forallVar := v ]})
            (interp_to_va_default VA arg {[ forallVar := v ]})
            (fun r => foas_to_phoas VA post ({[ forallVar := v ]} ∪ {[ result := r ]})))
    end.

  Definition foas_func_contract_to_phoas_contract (V : Set) (VA : Phoas.LogicalValue V)
    (c : Foas.FuncContract) : FuncContract V :=
    match c with
    | Foas.MkFuncContract func c => MkFuncContract func (foas_contract_to_phoas_contract VA c)
    end.

  Definition foas_prog_contract_to_phoas_contract (V : Set) (VA : Phoas.LogicalValue V)
    (cs : Foas.ProgContract) : ProgContract V :=
    map (foas_func_contract_to_phoas_contract VA) cs.

    
  Definition R (A : Set) : Set := stringset -> A.
  Definition ret (A:Set) (a:A) : R A := fun i => a.
  Definition bind (A B:Set) (m : R A) (k : A->R B) : R B :=
     fun r => k (m r) r.
  
  #[global] Instance R_logicVariable : Phoas.LogicalValue (R PL.Arith) :=
    {
    lit i:= ret (PL.Lit i);
    add x y := bind x (fun v1 =>
              bind y (fun v2 =>
              ret (PL.Add v1 v2)));
    sub x y := bind x (fun v1 =>
              bind y (fun v2 =>
              ret (PL.Sub v1 v2)));
    mul x y := bind x (fun v1 =>
              bind y (fun v2 =>
              ret (PL.Mul v1 v2)))
    }.


  (* The variables of the PHOAS proposition are readers [R PL.Arith]: expressions
     that are computed from the set of variable names in scope. *)
  Fixpoint phoas_to_foas (Γ : stringset) (p : Phoas.prop (R PL.Arith)) : Foas.prop :=
    match p with
    | Phoas.T _ => Foas.T
    | Phoas.F _ => Foas.F
    | Phoas.Implies l r => Foas.Implies (phoas_to_foas Γ l) (phoas_to_foas Γ r)
    | Phoas.And l r => Foas.And (phoas_to_foas Γ l) (phoas_to_foas Γ r)
    | Phoas.Or l r => Foas.Or (phoas_to_foas Γ l) (phoas_to_foas Γ r)
    | Phoas.Forall f =>
        let x := fresh_string_of_set "x" Γ in
        Foas.Forall x
          (phoas_to_foas (union Γ (singleton x))
             (f (ret (PL.Var x))))
    | Phoas.Exists f =>
        let x := fresh_string_of_set "x" Γ in
        Foas.Exists x
          (phoas_to_foas (union Γ (singleton x))
             (f (ret (PL.Var x))))
    | Phoas.Cmp r a b => Foas.Cmp r (a Γ) (b Γ)
    end.


   Definition example : Foas.prop  := Foas.Forall "x" 
                                                
                                                 (Foas.Cmp SmallerThan (PL.Lit 0%Z) (PL.Var "x")).
     

  

     Definition exampleInverse : phoas_to_foas ∅ (@foas_to_phoas (R PL.Arith) R_logicVariable example (empty : stringmap (R PL.Arith)) ) = example.
     Proof.
     
     vm_compute. reflexivity.  
     Qed.
     Set Printing Implicit.

     

   
End Phoas.
