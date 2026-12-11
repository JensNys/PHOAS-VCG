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

From Phoas Require Import programmingLanguage foas phoas.

Module Hoas.


Inductive prop : Set :=
  | T
  | F
  | Implies (l : prop) (r : prop)
  | And (l : prop ) (r : prop)
  | Or (l : prop ) (r : prop)
  | Forall (f : PL.Value ->  prop)
  | Exists (f : PL.Value ->  prop)
  | Cmp (r:Relop) (a : PL.Value) (b:PL.Value).

  Fixpoint phoas_to_hoas (phoasProp : Phoas.prop PL.Value ) : prop :=
    match phoasProp with
      | Phoas.T _ => T
      | Phoas.F _=> F
      | Phoas.Implies l r => Implies (phoas_to_hoas l) (phoas_to_hoas r)
      | Phoas.And l r => And (phoas_to_hoas l) (phoas_to_hoas r)
      | Phoas.Or l r => Or (phoas_to_hoas l) (phoas_to_hoas r)
      | Phoas.Forall f => Forall (phoas_to_hoas ∘ f)
      | Phoas.Exists f => Exists (phoas_to_hoas ∘ f)
      | Phoas.Cmp c l r => Cmp c l r 
      end.
  Fixpoint hoas_to_phoas (phoasProp : prop) : Phoas.prop PL.Value  :=
    match phoasProp with
      | T => Phoas.T _
      | F => Phoas.F _
      | Implies l r => Phoas.Implies (hoas_to_phoas l) (hoas_to_phoas r)
      | And l r => Phoas.And (hoas_to_phoas l) (hoas_to_phoas r)
      | Or l r => Phoas.Or (hoas_to_phoas l) (hoas_to_phoas r)
      | Forall f => Phoas.Forall (hoas_to_phoas ∘ f)
      | Exists f => Phoas.Exists (hoas_to_phoas ∘ f)
      | Cmp c l r => Phoas.Cmp c l r
      
      end.
  
  Inductive Contract  :=
     | ForallC (f: PL.Value -> Contract)
     | HoareTriple (pre : prop) (arg:PL.Value) (post :PL.Value -> prop).

  (* the contract of a function, and of a program, as in phoas.v *)
  Inductive FuncContract :=
     | MkFuncContract (func : PL.Func) (contract : Contract).

  Definition ProgContract := list FuncContract.

  Definition contract_func (c : FuncContract) : PL.Func :=
    match c with MkFuncContract func _ => func end.

  Definition program (cs : ProgContract) : PL.Prog :=
    PL.Program (map contract_func cs).

  (* a PHOAS contract over values is a HOAS contract *)
  Fixpoint phoas_to_hoas_contract (c : Phoas.Contract PL.Value) : Contract :=
    match c with
    | Phoas.ForallC f => ForallC (fun v => phoas_to_hoas_contract (f v))
    | Phoas.HoareTriple pre arg post =>
        HoareTriple (phoas_to_hoas pre) arg (fun r => phoas_to_hoas (post r))
    end.

  Definition phoas_to_hoas_func_contract (c : Phoas.FuncContract PL.Value) : FuncContract :=
    match c with Phoas.MkFuncContract func c => MkFuncContract func (phoas_to_hoas_contract c) end.

  Definition phoas_to_hoas_prog_contract (cs : Phoas.ProgContract PL.Value) : ProgContract :=
    map phoas_to_hoas_func_contract cs.

  (* and the other way around *)
  Fixpoint hoas_to_phoas_contract (c : Contract) : Phoas.Contract PL.Value :=
    match c with
    | ForallC f => Phoas.ForallC (fun v => hoas_to_phoas_contract (f v))
    | HoareTriple pre arg post =>
        Phoas.HoareTriple (hoas_to_phoas pre) arg (fun r => hoas_to_phoas (post r))
    end.

  Definition hoas_to_phoas_func_contract (c : FuncContract) : Phoas.FuncContract PL.Value :=
    match c with MkFuncContract func c => Phoas.MkFuncContract func (hoas_to_phoas_contract c) end.

  Definition hoas_to_phoas_prog_contract (cs : ProgContract) : Phoas.ProgContract PL.Value :=
    map hoas_to_phoas_func_contract cs.

  (* the HOAS contract of a FOAS contract, via the PHOAS contract: the logic
     variables become meta-level values *)
  Definition foas_contract_to_hoas_contract (c : Foas.Contract) : Contract :=
    phoas_to_hoas_contract (Phoas.foas_contract_to_phoas_contract Phoas.valueLogicalValue c).

  Definition foas_func_contract_to_hoas_contract (c : Foas.FuncContract) : FuncContract :=
    phoas_to_hoas_func_contract (Phoas.foas_func_contract_to_phoas_contract Phoas.valueLogicalValue c).

  Definition foas_prog_contract_to_hoas_contract (cs : Foas.ProgContract) : ProgContract :=
    map foas_func_contract_to_hoas_contract cs.




  Lemma inverse_formula (p: Phoas.prop PL.Value) : hoas_to_phoas (phoas_to_hoas p) = p.
  Proof.
  induction p.
  - simpl. reflexivity.
  - simpl. reflexivity.
  - simpl; f_equal;try(apply IHp1);try(apply IHp2).
  - simpl; f_equal;try(apply IHp1);try(apply IHp2).
  - simpl; f_equal;try(apply IHp1);try(apply IHp2).
  - simpl. f_equal. unfold "∘".  extensionality v. apply H.
  - simpl. f_equal. unfold "∘".  extensionality v. apply H.
  - simpl. reflexivity.
  Qed.
  Lemma inverse_formula2 (p: prop) : phoas_to_hoas (hoas_to_phoas p) = p.
  Proof.
  induction p.
  - simpl. reflexivity.
  - simpl. reflexivity.
  - simpl; f_equal;try(apply IHp1);try(apply IHp2).
  - simpl; f_equal;try(apply IHp1);try(apply IHp2).
  - simpl; f_equal;try(apply IHp1);try(apply IHp2).
  - simpl. f_equal. unfold "∘".  extensionality v. apply H.
  - simpl. f_equal. unfold "∘".  extensionality v. apply H.
  - simpl. reflexivity.
  Qed.



  Lemma inverse_contract (c : Phoas.Contract PL.Value) :
    hoas_to_phoas_contract (phoas_to_hoas_contract c) = c.
  Proof.
  induction c as [f IH | pre arg post]; simpl.
  - f_equal. extensionality v. apply IH.
  - rewrite inverse_formula. f_equal. extensionality r. apply inverse_formula.
  Qed.

  Lemma inverse_prog_contract (cs : Phoas.ProgContract PL.Value) :
    hoas_to_phoas_prog_contract (phoas_to_hoas_prog_contract cs) = cs.
  Proof.
  unfold hoas_to_phoas_prog_contract, phoas_to_hoas_prog_contract.
  rewrite map_map. rewrite <- (map_id cs) at 2. apply map_ext.
  intros [func c]. simpl. rewrite inverse_contract. reflexivity.
  Qed.



  Fixpoint semant  (p : prop ) : Prop :=
    match p with
    | T => True
    | F => False
    | Implies l r => forall _: (semant l), (semant r)
    | And l r => and (semant l) (semant r)
    | Or l r => or (semant l) (semant r)
    | Forall f =>   forall x, (semant (f x))
    | Exists f =>   exists x, (semant (f x))
    | Cmp r a b => (semant_Relop r) (a ) (b )
    end.
  
  (* a function contract holds for program p *)
  Definition func_contract_semant (p : PL.Prog) (contract : FuncContract) : Prop :=
    forall func pre (arg : PL.Value->PL.Value) (post : PL.Value->PL.Value->prop),
       contract = MkFuncContract func (ForallC (fun v => HoareTriple (pre v) (arg v) (post v))) ->
       forall inp result, semant (pre inp) ->
               PL.evalFunc p func (arg inp) result ->
               semant (post inp result).

  (* every function contract holds for the program of the contracts *)
  Definition prog_contract_semant (cs : ProgContract) : Prop :=
    List.Forall (func_contract_semant (program cs)) cs.



  Lemma preserves_semantics (p:Phoas.prop PL.Value): Hoas.semant (Hoas.phoas_to_hoas p) <-> Phoas.semant p.
  Proof.
  induction p.
  - simpl. reflexivity.
  - simpl. reflexivity.
  - simpl; try(rewrite IHp1; rewrite IHp2); reflexivity.
  - simpl; try(rewrite IHp1; rewrite IHp2); reflexivity.
  - simpl; try(rewrite IHp1; rewrite IHp2); reflexivity.
  - simpl. split. + intros. eapply H. eapply H0.
                  + intros. eapply H. eapply H0.
  - simpl. split. + intros [v Hv]. exists v. eapply H. eapply Hv.
                  + intros [v Hv]. exists v. eapply H. eapply Hv.
  - simpl. reflexivity.
  Qed.  



End Hoas.
