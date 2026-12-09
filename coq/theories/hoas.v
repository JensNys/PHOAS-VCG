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
     | HoareTriple (pre : prop) (program : PL.Prog) (arg:PL.Value) (post :PL.Value -> prop).

  (* a PHOAS contract over values is a HOAS contract *)
  Fixpoint phoas_to_hoas_contract (c : Phoas.Contract PL.Value) : Contract :=
    match c with
    | Phoas.ForallC f => ForallC (fun v => phoas_to_hoas_contract (f v))
    | Phoas.HoareTriple pre prog arg post =>
        HoareTriple (phoas_to_hoas pre) prog arg (fun r => phoas_to_hoas (post r))
    end.

  (* and the other way around *)
  Fixpoint hoas_to_phoas_contract (c : Contract) : Phoas.Contract PL.Value :=
    match c with
    | ForallC f => Phoas.ForallC (fun v => hoas_to_phoas_contract (f v))
    | HoareTriple pre prog arg post =>
        Phoas.HoareTriple (hoas_to_phoas pre) prog arg (fun r => hoas_to_phoas (post r))
    end.

  (* the HOAS contract of a FOAS contract, via the PHOAS contract: the logic
     variables become meta-level values *)
  Definition foas_contract_to_hoas_contract (c : Foas.Contract) : Contract :=
    phoas_to_hoas_contract (Phoas.foas_contract_to_phoas_contract Phoas.valueLogicalValue c).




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
  induction c as [f IH | pre prog arg post]; simpl.
  - f_equal. extensionality v. apply IH.
  - rewrite inverse_formula. f_equal. extensionality r. apply inverse_formula.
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
  
  Definition contract_semant (contract:Hoas.Contract ) :Prop := forall  pre prog (arg : PL.Value->PL.Value) (post : PL.Value->PL.Value->prop),
       contract= (ForallC (fun v => HoareTriple (pre v) prog (arg v) (post v) )) ->
       forall inp result, semant (pre inp) ->
               PL.evalProg prog (arg inp) result ->
               semant (post inp result).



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
