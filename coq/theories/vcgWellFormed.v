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

From Phoas Require Import programmingLanguage foas phoas hoas vcGen.

(* Well-formedness (well-scopedness) of the verification condition generator.
   This file mirrors vcgRelated.v: every [WfX]/[wf_x] here has a binary
   counterpart [RelX]/[rel_x] there, in the same order.

   Naming conventions:
   - predicates of type [WF World X] (and their type classes) are CamelCase
     and start with [Wf];
   - lemmas are snake_case and start with [wf_], followed by the name of the
     function they are about (e.g. [wf_lookupWstore] is about [lookupWstore]);
   - hypotheses are named [H...], e.g. [Hacc], [Hpost], [Hstore]. *)



(* ================================================================== *)
(* Part 1: Kripke-style well-formedness, independent of the object language *)
(* ================================================================== *)

(* A well-formedness predicate on [X], indexed by worlds. *)
Definition WF (World : Set) (X : Set) := World -> X -> Prop.

(* Well-formedness is preserved when moving to a larger world. *)
Class WfWeakening {World X : Set} (acc : relation World) (wf_X : WF World X) := {
  wf_weaken : forall (w w' : World) (x : X), acc w w' -> wf_X w x -> wf_X w' x
}.

Section Kripke.
  Context {World : Set} (acc : relation World).

  (* functions map well-formed arguments to well-formed results *)
  Definition WfFunc {A B : Set} (wf_A : WF World A) (wf_B : WF World B) : WF World (A -> B) :=
    fun w f => forall (a : A), wf_A w a -> wf_B w (f a).

  (* well-formed in every larger world *)
  Definition WfBox {A : Set} (wf_A : WF World A) : WF World A :=
    fun w a => forall w', acc w w' -> wf_A w' a.

  Definition WfUnit : WF World unit :=
    fun w u => True.

  Inductive WfOption {A : Set} (wf_A : WF World A) (w : World) : option A -> Prop :=
    | WfNone : WfOption wf_A w None
    | WfSome (a : A) : wf_A w a -> WfOption wf_A w (Some a).

  Lemma wf_option_weaken {A : Set} (wf_A : WF World A) (Hweaken : WfWeakening acc wf_A)
    (w w' : World) (o : option A) :
    acc w w' -> WfOption wf_A w o -> WfOption wf_A w' o.
  Proof.
    intros Hacc Ho.
    destruct Ho; constructor.
    eapply wf_weaken; eauto.
  Qed.

End Kripke.

Declare Scope wf_scope.
Delimit Scope wf_scope with wf.
Notation "A ↣ B" := (WfFunc A%wf B%wf)
  (at level 99, B at level 200, right associativity) : wf_scope.
Local Open Scope wf_scope.



(* ================================================================== *)
(* Part 2: Well-formedness of PHOAS propositions                       *)
(* ================================================================== *)

Section Props.
  Context {World : Set} (acc : relation World).
  Variable (A : Set) (wf_A : WF World A).

  Inductive WfProp (w : World) : Phoas.prop A -> Prop :=
    | WfT : WfProp w (Phoas.T A)
    | WfF : WfProp w (Phoas.F A)
    | WfImplies {l r : Phoas.prop A} :
        WfProp w l -> WfProp w r -> WfProp w (Phoas.Implies l r)
    | WfAnd {l r : Phoas.prop A} :
        WfProp w l -> WfProp w r -> WfProp w (Phoas.And l r)
    | WfOr {l r : Phoas.prop A} :
        WfProp w l -> WfProp w r -> WfProp w (Phoas.Or l r)
    | WfForall {f : A -> Phoas.prop A} :
        (forall (a : A) w', acc w w' -> wf_A w' a -> WfProp w' (f a)) ->
        WfProp w (Phoas.Forall f)
    | WfExists {f : A -> Phoas.prop A} :
        (forall (a : A) w', acc w w' -> wf_A w' a -> WfProp w' (f a)) ->
        WfProp w (Phoas.Exists f)
    | WfCmp {r : Relop} {a b : A} :
        wf_A w a -> wf_A w b -> WfProp w (Phoas.Cmp r a b).

  Inductive WfContract (w : World) : Phoas.Contract A -> Prop :=
    | WfForallC {f : A -> Phoas.Contract A} :
        (forall (a : A) w', acc w w' -> wf_A w' a -> WfContract w' (f a)) ->
        WfContract w (Phoas.ForallC f)
    | WfHoareTriple {pre : Phoas.prop A} {arg : A} {post : A -> Phoas.prop A} :
        WfProp w pre ->
        wf_A w arg ->
        (forall (result : A) w', acc w w' -> wf_A w' result -> WfProp w' (post result)) ->
        WfContract w (Phoas.HoareTriple pre arg post).

  Definition WfFuncContract (w : World) (c : Phoas.FuncContract A) : Prop :=
    match c with Phoas.MkFuncContract _ contract => WfContract w contract end.

  (* every function contract is well-formed *)
  Definition WfProgContract (w : World) (cs : Phoas.ProgContract A) : Prop :=
    List.Forall (WfFuncContract w) cs.

End Props.



(* ================================================================== *)
(* Part 3: Object-language specific well-formedness                    *)
(* ================================================================== *)

(* ------------------------------------------------------------------ *)
(* 3.1 Logic variables and stores                                      *)
(* ------------------------------------------------------------------ *)

(* the operations of a logic variable preserve well-formedness *)
Class WfLogicalValue {World V : Set} (LV : Phoas.LogicalValue V) (wf_V : WF World V) := {
  wf_lit : forall w n, wf_V w (LV.(Phoas.lit) n);
  wf_add : forall w a b, wf_V w a -> wf_V w b -> wf_V w (LV.(Phoas.add) a b);
  wf_sub : forall w a b, wf_V w a -> wf_V w b -> wf_V w (LV.(Phoas.sub) a b);
  wf_mul : forall w a b, wf_V w a -> wf_V w b -> wf_V w (LV.(Phoas.mul) a b)
}.

(* every variable in the store is bound to a well-formed value *)
Definition WfStore {World V : Set} (wf_V : WF World V) : WF World (stringmap V) :=
  fun w store => forall x, WfOption wf_V w (store !! x).



(* ------------------------------------------------------------------ *)
(* 3.2 Concrete worlds: sets of variables in scope                     *)
(* ------------------------------------------------------------------ *)

(* expressions whose variables are in scope *)
Definition WfArith : WF stringset PL.Arith :=
  fun Γ a => PL.wfarith Γ a.

(* A reader is well-formed in Γ if it produces a well-formed expression in
   every larger scope. Quantifying over all larger scopes makes [WfReader]
   closed under weakening (a reader may compute something different in a
   larger scope). *)
Definition WfReader : WF stringset (Phoas.R PL.Arith) :=
  fun Γ m => forall Γ', Γ ⊆ Γ' -> WfArith Γ' (m Γ').

Lemma wf_lit_arith (Γ : stringset) (n : PL.Value) :
  WfArith Γ (Phoas.arithLogicalValue.(Phoas.lit) n).
Proof.
  constructor.
Qed.

Lemma wf_add_arith (Γ : stringset) (a b : PL.Arith) :
  WfArith Γ a -> WfArith Γ b -> WfArith Γ (Phoas.arithLogicalValue.(Phoas.add) a b).
Proof.
  intros Ha Hb.
  constructor; assumption.
Qed.

Lemma wf_sub_arith (Γ : stringset) (a b : PL.Arith) :
  WfArith Γ a -> WfArith Γ b -> WfArith Γ (Phoas.arithLogicalValue.(Phoas.sub) a b).
Proof. intros Ha Hb. constructor; assumption. Qed.

Lemma wf_mul_arith (Γ : stringset) (a b : PL.Arith) :
  WfArith Γ a -> WfArith Γ b -> WfArith Γ (Phoas.arithLogicalValue.(Phoas.mul) a b).
Proof. intros Ha Hb. constructor; assumption. Qed.

#[export] Instance wf_lv_arith : WfLogicalValue Phoas.arithLogicalValue WfArith := {
  wf_lit := wf_lit_arith;
  wf_add := wf_add_arith;
  wf_sub := wf_sub_arith;
  wf_mul := wf_mul_arith
}.

Lemma wf_weaken_arith (Γ Γ' : stringset) (a : PL.Arith) :
  Γ ⊆ Γ' -> WfArith Γ a -> WfArith Γ' a.
Proof.
  intros Hsub Ha.
  induction Ha.
  - constructor.
  - constructor. set_solver.
  - constructor; assumption.
  - constructor; assumption.
  - constructor; assumption.
Qed.

#[export] Instance wf_weakening_arith : WfWeakening subseteq WfArith := {
  wf_weaken := wf_weaken_arith
}.

Lemma wf_lit_reader (Γ : stringset) (n : PL.Value) :
  WfReader Γ (Phoas.R_logicVariable.(Phoas.lit) n).
Proof.
  intros Γ' Hsub.
  constructor.
Qed.

Lemma wf_add_reader (Γ : stringset) (a b : Phoas.R PL.Arith) :
  WfReader Γ a -> WfReader Γ b -> WfReader Γ (Phoas.R_logicVariable.(Phoas.add) a b).
Proof.
  intros Ha Hb Γ' Hsub.
  constructor; [apply Ha | apply Hb]; exact Hsub.
Qed.

Lemma wf_sub_reader (Γ : stringset) (a b : Phoas.R PL.Arith) :
  WfReader Γ a -> WfReader Γ b -> WfReader Γ (Phoas.R_logicVariable.(Phoas.sub) a b).
Proof. intros Ha Hb Γ' Hsub. constructor; [apply Ha | apply Hb]; exact Hsub. Qed.

Lemma wf_mul_reader (Γ : stringset) (a b : Phoas.R PL.Arith) :
  WfReader Γ a -> WfReader Γ b -> WfReader Γ (Phoas.R_logicVariable.(Phoas.mul) a b).
Proof. intros Ha Hb Γ' Hsub. constructor; [apply Ha | apply Hb]; exact Hsub. Qed.

#[export] Instance wf_lv_reader : WfLogicalValue Phoas.R_logicVariable WfReader := {
  wf_lit := wf_lit_reader;
  wf_add := wf_add_reader;
  wf_sub := wf_sub_reader;
  wf_mul := wf_mul_reader
}.

(* [WfReader] is closed under weakening by construction *)
Lemma wf_weaken_reader (Γ Γ' : stringset) (m : Phoas.R PL.Arith) :
  Γ ⊆ Γ' -> WfReader Γ m -> WfReader Γ' m.
Proof.
  intros Hsub Hm Γ'' Hsub'.
  apply Hm. etransitivity; eassumption.
Qed.

#[export] Instance wf_weakening_reader : WfWeakening subseteq WfReader := {
  wf_weaken := wf_weaken_reader
}.



(* ------------------------------------------------------------------ *)
(* 3.3 FOAS propositions and contracts                                 *)
(* ------------------------------------------------------------------ *)

Module Foas_wf.

  Inductive WfProp (Γ : stringset) : Foas.prop -> Prop :=
    | WfT : WfProp Γ Foas.T
    | WfF : WfProp Γ Foas.F
    | WfImplies l r : WfProp Γ l -> WfProp Γ r -> WfProp Γ (Foas.Implies l r)
    | WfAnd l r : WfProp Γ l -> WfProp Γ r -> WfProp Γ (Foas.And l r)
    | WfOr l r : WfProp Γ l -> WfProp Γ r -> WfProp Γ (Foas.Or l r)
    | WfForall (x : string) (body : Foas.prop) :
        WfProp (Γ ∪ {[x]}) body -> WfProp Γ (Foas.Forall x body)
    | WfExists (x : string) (body : Foas.prop) :
        WfProp (Γ ∪ {[x]}) body -> WfProp Γ (Foas.Exists x body)
    | WfCmp r a b : WfArith Γ a -> WfArith Γ b -> WfProp Γ (Foas.Cmp r a b).

  Definition WfContract (c : Foas.Contract) : Prop :=
    match c with
    | Foas.MkContract forallVar pre arg result post =>
        WfProp {[forallVar]} pre /\
        WfArith {[forallVar]} arg /\
        forallVar <> result /\
        WfProp ({[forallVar]} ∪ {[result]}) post
    end.

  Definition WfFuncContract (c : Foas.FuncContract) : Prop :=
    match c with Foas.MkFuncContract _ contract => WfContract contract end.

  Definition WfProgContract (cs : Foas.ProgContract) : Prop :=
    List.Forall WfFuncContract cs.

End Foas_wf.



(* ------------------------------------------------------------------ *)
(* 3.4 Translation from FOAS and the verification condition generator  *)
(* ------------------------------------------------------------------ *)

Section Vcg.
  Variable (World : Set) (acc : relation World) (Hpreorder : PreOrder acc).
  Variable (V : Set) (wf_V : WF World V) (LV : Phoas.LogicalValue V).
  Variable (HLV : WfLogicalValue LV wf_V) (Hweaken : WfWeakening acc wf_V).

  (* worlds only grow: [acc] is reflexive and transitive *)
  #[local] Hint Extern 1 (acc _ _) => reflexivity : core.
  #[local] Hint Extern 2 (acc _ _) => (etransitivity; eassumption) : core.

  Notation "□ A" := (WfBox acc A%wf) (at level 50, A at level 9) : wf_scope.

  (* a chain of growing worlds: acc w0 w1, acc w1 w2, ... gives acc w0 wn *)
  Local Ltac grow := repeat first [ eassumption | reflexivity | (etransitivity; [eassumption |]) ].

  (* stores *)

  Lemma wf_store_weaken (w w' : World) (store : stringmap V) :
    acc w w' -> WfStore wf_V w store -> WfStore wf_V w' store.
  Proof using Hweaken V World acc wf_V.
    intros Hacc Hstore x.
    eapply wf_option_weaken; eauto.
  Qed.

  (* propositions and contracts *)

  Lemma wf_prop_weaken (w w' : World) (p : Phoas.prop V) :
    acc w w' -> WfProp acc wf_V w p -> WfProp acc wf_V w' p.
  Proof using Hpreorder Hweaken V World acc wf_V.
    intros Hacc Hp. revert w' Hacc.
    induction Hp as [w | w | w l r Hl IHl Hr IHr | w l r Hl IHl Hr IHr | w l r Hl IHl Hr IHr
                    | w f Hf IH | w f Hf IH | w r a b Ha Hb]; intros w' Hacc.
    - constructor.
    - constructor.
    - constructor; auto.
    - constructor; auto.
    - constructor; auto.
    - constructor. intros v w1 Hacc1 Hv. apply Hf; eauto.
    - constructor. intros v w1 Hacc1 Hv. apply Hf; eauto.
    - constructor; eapply wf_weaken; eauto.
  Qed.

  Lemma wf_contract_weaken (w w' : World) (c : Phoas.Contract V) :
    acc w w' -> WfContract acc wf_V w c -> WfContract acc wf_V w' c.
  Proof using Hpreorder Hweaken V World acc wf_V.
    intros Hacc Hc. revert w' Hacc.
    induction Hc as [w f Hf IH | w pre arg post Hpre Harg Hpost]; intros w' Hacc.
    - constructor. intros v w1 Hacc1 Hv. apply Hf; eauto.
    - constructor.
      + eapply wf_prop_weaken; eauto.
      + eapply wf_weaken; eauto.
      + intros r w1 Hacc1 Hr. apply Hpost; eauto.
  Qed.

  Lemma wf_prog_contract_weaken (w w' : World) (cs : Phoas.ProgContract V) :
    acc w w' -> WfProgContract acc wf_V w cs -> WfProgContract acc wf_V w' cs.
  Proof using Hpreorder Hweaken V World acc wf_V.
    intros Hacc Hcs. eapply Forall_impl; [exact Hcs |].
    intros [func c] Hc. eapply wf_contract_weaken; eauto.
  Qed.

  (* stores *)

  Lemma wf_store_singleton (w : World) (x : string) (v : V) :
    wf_V w v -> WfStore wf_V w {[x := v]}.
  Proof.
    intros Hv y.
    destruct (decide (y = x)) as [-> | Hne].
    - rewrite !lookup_singleton_eq. constructor. exact Hv.
    - rewrite !lookup_singleton_ne by congruence. constructor.
  Qed.

  Lemma wf_store_insert (w : World) (x : string) (v : V) (store : stringmap V) :
    wf_V w v -> WfStore wf_V w store -> WfStore wf_V w (<[x := v]> store).
  Proof.
    intros Hv Hstore y.
    destruct (decide (y = x)) as [-> | Hne].
    - rewrite !lookup_insert_eq. constructor. exact Hv.
    - rewrite !lookup_insert_ne by congruence. apply Hstore.
  Qed.

  Lemma wf_store_delete (w : World) (x : string) (store : stringmap V) :
    WfStore wf_V w store -> WfStore wf_V w (delete x store).
  Proof.
    intros Hstore y.
    destruct (decide (y = x)) as [-> | Hne].
    - rewrite !lookup_delete_eq. constructor.
    - rewrite !lookup_delete_ne by congruence. apply Hstore.
  Qed.

  Lemma wf_store_union (w : World) (store store' : stringmap V) :
    WfStore wf_V w store -> WfStore wf_V w store' -> WfStore wf_V w (store ∪ store').
  Proof.
    intros Hstore Hstore' x.
    rewrite !lookup_union.
    destruct (Hstore x); destruct (Hstore' x); constructor; assumption.
  Qed.

  (* translation from FOAS *)

  Lemma wf_interp_to_va_default (a : PL.Arith) (w : World) (store : stringmap V)
    (Hstore : WfStore wf_V w store) :
    wf_V w (Phoas.interp_to_va_default LV a store).
  Proof using HLV LV V World wf_V.
    induction a; simpl.
    - apply wf_lit.
    - (* if x is in the store, its value is well-formed; otherwise we default to lit 0 *)
      destruct (Hstore x); [apply wf_lit | assumption].
    - apply wf_add; assumption.
    - apply wf_sub; assumption.
    - apply wf_mul; assumption.
  Qed.

  Lemma wf_interp_to_va_crash (a : PL.Arith) (w : World) (store : stringmap V)
    (Hstore : WfStore wf_V w store) :
    WfOption wf_V w (Phoas.interp_to_va_crash LV a store).
  Proof using HLV LV V World wf_V.
    induction a; simpl.
    - constructor. apply wf_lit.
    - apply Hstore.
    - destruct IHa1; [constructor |].
      destruct IHa2; [constructor |].
      constructor. apply wf_add; assumption.
    - destruct IHa1; [constructor |].
      destruct IHa2; [constructor |].
      constructor. apply wf_sub; assumption.
    - destruct IHa1; [constructor |].
      destruct IHa2; [constructor |].
      constructor. apply wf_mul; assumption.
  Qed.

  Lemma wf_foas_to_phoas (p : Foas.prop) (w : World) (store : stringmap V)
    (Hstore : WfStore wf_V w store) :
    WfProp acc wf_V w (Phoas.foas_to_phoas LV p store).
  Proof using HLV Hweaken LV V World acc wf_V.
    revert w store Hstore.
    induction p; intros w store Hstore; simpl.
    - constructor.
    - constructor.
    - constructor; auto.
    - constructor; auto.
    - constructor; auto.
    - (* Forall *)
      constructor.
      intros v w1 Hacc1 Hv.
      apply IHp.
      apply wf_store_insert; [exact Hv |].
      eapply wf_store_weaken; eauto.
    - (* Exists: same reasoning as Forall *)
      constructor.
      intros v w1 Hacc1 Hv.
      apply IHp.
      apply wf_store_insert; [exact Hv |].
      eapply wf_store_weaken; eauto.
    - constructor; apply wf_interp_to_va_default; exact Hstore.
  Qed.

  (* the store monad *)

  Definition WfPost {A : Set} (wf_A : WF World A) : WF World (A -> stringmap V -> Phoas.prop V) :=
    wf_A ↣ WfStore wf_V ↣ WfProp acc wf_V.

  Definition WfWstore {A : Set} (wf_A : WF World A) : WF World (vcg.Wstore V A) :=
    (□ (WfPost wf_A)) ↣ WfStore wf_V ↣ WfProp acc wf_V.

  Lemma wf_ret {A : Set} (wf_A : WF World A) (w : World) (a : A) (Ha : wf_A w a) :
    WfWstore wf_A w (vcg.ret a).
  Proof using Hpreorder V World acc wf_V.
    intros post Hpost store Hstore.
    eapply Hpost; eauto.
  Qed.

  Lemma wf_bind {A B : Set} (wf_A : WF World A) (wf_B : WF World B) (w : World)
    (m : vcg.Wstore V A) (k : A -> vcg.Wstore V B)
    (Hm : WfWstore wf_A w m) (Hk : (□ (wf_A ↣ WfWstore wf_B)) w k) :
    WfWstore wf_B w (vcg.bind m k).
  Proof using Hpreorder V World acc wf_V.
    unfold vcg.bind, WfWstore, WfPost, WfFunc, WfBox in *.
    intros post Hpost store Hstore.
    (* first run m, ... *)
    apply Hm; [| exact Hstore].
    intros w1 Hacc1 a Ha store1 Hstore1.
    (* ... then run k on its result *)
    apply (Hk w1 Hacc1 a Ha); [| exact Hstore1].
    intros w2 Hacc2 b Hb store2 Hstore2.
    apply Hpost; [etransitivity; eassumption | exact Hb | exact Hstore2].
  Qed.

  Lemma wf_lookupWstore (w : World) (x : string) :
    WfWstore wf_V w (vcg.lookupWstore x).
  Proof using Hpreorder V World acc wf_V.
    unfold vcg.lookupWstore.
    intros post Hpost store Hstore.
    destruct (Hstore x).
    - constructor.
    - apply Hpost; eauto.
  Qed.

  Lemma wf_lookupWstore_safe (w : World) (x : string) :
    WfWstore (WfOption wf_V) w (vcg.lookupWstore_safe x).
  Proof using Hpreorder V World acc wf_V.
    unfold vcg.lookupWstore_safe.
    intros post Hpost store Hstore.
    apply Hpost; eauto.
  Qed.

  Lemma wf_insertWstore (w : World) (x : string) (v : V) (Hv : wf_V w v) :
    WfWstore WfUnit w (vcg.insertWstore x v).
  Proof using Hpreorder V World acc wf_V.
    unfold vcg.insertWstore.
    intros post Hpost store Hstore.
    apply (Hpost w ltac:(reflexivity) tt I).
    apply wf_store_insert; assumption.
  Qed.

  Lemma wf_deleteWstore (w : World) (x : string) :
    WfWstore WfUnit w (vcg.deleteWstore x).
  Proof using Hpreorder V World acc wf_V.
    unfold vcg.deleteWstore.
    intros post Hpost store Hstore.
    apply (Hpost w ltac:(reflexivity) tt I).
    apply wf_store_delete; assumption.
  Qed.

  Lemma wf_restoreWstore (w : World) (x : string) (o : option V) (Ho : WfOption wf_V w o) :
    WfWstore WfUnit w (vcg.restoreWstore x o).
  Proof using Hpreorder V World acc wf_V.
    destruct Ho; simpl.
    - apply wf_deleteWstore.
    - apply wf_insertWstore; assumption.
  Qed.

  Lemma wf_assumeWstore (w : World) (p : Phoas.prop V) (Hp : WfProp acc wf_V w p) :
    WfWstore WfUnit w (vcg.assumeWstore p).
  Proof using Hpreorder V World acc wf_V.
    unfold vcg.assumeWstore.
    intros post Hpost store Hstore.
    constructor; [exact Hp |].
    apply (Hpost w ltac:(reflexivity) tt I).
    exact Hstore.
  Qed.

  Lemma wf_assertWstore (w : World) (p : Phoas.prop V) (Hp : WfProp acc wf_V w p) :
    WfWstore WfUnit w (vcg.assertWstore p).
  Proof using Hpreorder V World acc wf_V.
    unfold vcg.assertWstore.
    intros post Hpost store Hstore.
    constructor; [exact Hp |].
    apply (Hpost w ltac:(reflexivity) tt I).
    exact Hstore.
  Qed.

  Lemma wf_angelic (w : World) :
    WfWstore wf_V w (@vcg.angelic V).
  Proof using Hpreorder Hweaken V World acc wf_V.
    unfold vcg.angelic.
    intros post Hpost store Hstore.
    constructor. intros v w1 Hacc1 Hv.
    apply Hpost; [exact Hacc1 | exact Hv | eapply wf_store_weaken; eauto].
  Qed.

  Lemma wf_demonic (w : World) :
    WfWstore wf_V w (@vcg.demonic V).
  Proof using Hpreorder Hweaken V World acc wf_V.
    unfold vcg.demonic.
    intros post Hpost store Hstore.
    constructor. intros v w1 Hacc1 Hv.
    apply Hpost; [exact Hacc1 | exact Hv | eapply wf_store_weaken; eauto].
  Qed.

  Lemma wf_demonicWstore {A : Set} (wf_A : WF World A) (w : World)
    (m1 m2 : vcg.Wstore V A) (Hm1 : WfWstore wf_A w m1) (Hm2 : WfWstore wf_A w m2) :
    WfWstore wf_A w (vcg.demonicWstore m1 m2).
  Proof using Hpreorder V World acc wf_V.
    unfold vcg.demonicWstore.
    intros post Hpost store Hstore.
    constructor; [apply Hm1 | apply Hm2]; assumption.
  Qed.

  (* the verification condition generator *)

  Lemma wf_exec_arith (a : PL.Arith) (w : World) :
    WfWstore wf_V w (vcg.exec_arith LV a).
  Proof using HLV Hpreorder Hweaken LV V World acc wf_V.
    revert w.
    induction a; intros w post Hpost store Hstore.
    - (* Lit *)
      simpl. eapply Hpost; eauto.
      apply wf_lit.
    - (* Var *)
      simpl. eapply wf_lookupWstore; eauto.
    - (* Add *)
      simpl. eapply wf_bind; eauto.
      intros w1 Hacc1 a Ha.
      eapply wf_bind with (wf_A := wf_V).
      + apply IHa2.
      + intros w2 Hacc2 b Hb.
        eapply wf_ret.
        apply wf_add.
        * eapply wf_weaken; eauto.
        * exact Hb.
    - (* Sub *)
      simpl. eapply wf_bind; eauto.
      intros w1 Hacc1 a Ha.
      eapply wf_bind with (wf_A := wf_V).
      + apply IHa2.
      + intros w2 Hacc2 b Hb.
        eapply wf_ret.
        apply wf_sub.
        * eapply wf_weaken; eauto.
        * exact Hb.
    - (* Mul *)
      simpl. eapply wf_bind; eauto.
      intros w1 Hacc1 a Ha.
      eapply wf_bind with (wf_A := wf_V).
      + apply IHa2.
      + intros w2 Hacc2 b Hb.
        eapply wf_ret.
        apply wf_mul.
        * eapply wf_weaken; eauto.
        * exact Hb.
  Qed.

  Lemma wf_exec_call (w : World) (inp : V) (c : Phoas.Contract V)
    (Hinp : wf_V w inp) (Hc : WfContract acc wf_V w c) :
    WfWstore wf_V w (vcg.exec_call inp c).
  Proof using HLV Hpreorder Hweaken LV V World acc wf_V.
    revert Hinp.
    induction Hc as [w f Hf IH | w pre arg post Hpre Harg Hpost]; intros Hinp; simpl.
    - (* the logic variables are chosen angelically *)
      eapply wf_bind; [apply wf_angelic |].
      intros w1 Hacc1 v Hv.
      apply IH; [exact Hacc1 | exact Hv | eapply wf_weaken; eauto].
    - (* the input is the argument of the contract *)
      eapply wf_bind.
      { apply wf_assertWstore. constructor; [exact Harg | exact Hinp]. }
      intros w1 Hacc1 _ _.
      (* the precondition holds *)
      eapply wf_bind.
      { apply wf_assertWstore. eapply wf_prop_weaken; eauto. }
      intros w2 Hacc2 _ _.
      (* the result is chosen demonically *)
      eapply wf_bind; [apply wf_demonic |].
      intros w3 Hacc3 r Hr.
      (* and the postcondition holds for it *)
      eapply wf_bind.
      { apply wf_assumeWstore. apply (Hpost r w3); [grow | exact Hr]. }
      intros w4 Hacc4 _ _.
      apply wf_ret. eapply wf_weaken; eauto.
  Qed.

  Lemma wf_failWstore {A : Set} (wf_A : WF World A) (w : World) :
    WfWstore wf_A w (@vcg.failWstore V A).
  Proof using Hpreorder V World acc wf_V.
    intros post Hpost store Hstore. constructor.
  Qed.

  (* the contract found for a call is one of the well-formed contracts *)
  Lemma wf_lookup_contract (w : World) (name : string) (cs : Phoas.ProgContract V) (c : Phoas.Contract V) :
    WfProgContract acc wf_V w cs -> vcg.lookup_contract name cs = Some c -> WfContract acc wf_V w c.
  Proof using V World acc wf_V.
    intros Hcs. induction Hcs as [| [func c'] rest Hc' Hrest IH]; simpl; [discriminate |].
    destruct (decide (PL.funcName func = name)); [intros [= <-]; exact Hc' | exact IH].
  Qed.

  Lemma wf_exec_stm (stm : PL.Stm) (w : World) (cs : Phoas.ProgContract V)
    (Hcs : WfProgContract acc wf_V w cs) :
    WfWstore wf_V w (vcg.exec_stm LV stm cs).
  Proof using HLV Hpreorder Hweaken LV V World acc wf_V.
    revert w Hcs.
    induction stm; intros w Hcs; simpl.
    - apply wf_exec_arith.
    - eapply wf_bind.
      + apply IHstm1.
        apply Hcs.
      + intros w1 Hacc1 v Hv.
        eapply wf_bind.
        * apply wf_lookupWstore_safe.
        * intros w2 Hacc2 previous Hprevious.
          eapply wf_bind.
          -- apply wf_insertWstore. eapply wf_weaken; eauto.
          -- intros w3 Hacc3 _ _.
             eapply wf_bind.
             ++ apply IHstm2. apply (wf_prog_contract_weaken (w := w)); [grow | exact Hcs].
             ++ intros w4 Hacc4 result Hresult.
                eapply wf_bind.
                ** apply wf_restoreWstore.
                   eapply (wf_option_weaken Hweaken); [| exact Hprevious]. eauto.
                ** intros w5 Hacc5 _ _.
                   eapply wf_ret.
                   eapply wf_weaken; eauto.
    - eapply wf_bind; [apply wf_exec_arith |].
      intros w1 Hacc1 v1 Hv1.
      eapply wf_bind; [apply wf_exec_arith |].
      intros w2 Hacc2 v2 Hv2.
      assert (Hcmp : WfProp acc wf_V w2 (Phoas.Cmp r v1 v2))
        by (constructor; [eapply wf_weaken; eauto | exact Hv2]).
      apply wf_demonicWstore.
      + (* the condition holds *)
        eapply wf_bind.
        * apply wf_assumeWstore. exact Hcmp.
        * intros w3 Hacc3 _ _. apply IHstm1. apply (wf_prog_contract_weaken (w := w)); [grow | exact Hcs].
      + (* the condition does not hold *)
        eapply wf_bind.
        * apply wf_assumeWstore. constructor; [exact Hcmp | constructor].
        * intros w3 Hacc3 _ _. apply IHstm2. apply (wf_prog_contract_weaken (w := w)); [grow | exact Hcs].
    - (* a call is specified by the contract of the function, if there is one *)
      eapply wf_bind; [apply wf_exec_arith |].
      intros w1 Hacc1 inp Hinp.
      destruct (vcg.lookup_contract name cs) as [c |] eqn:Hlookup.
      + apply wf_exec_call; [exact Hinp |].
        eapply wf_lookup_contract; [| exact Hlookup].
        apply (wf_prog_contract_weaken (w := w)); [grow | exact Hcs].
      + apply wf_failWstore.
  Qed.

  Lemma wf_wp (stm : PL.Stm) (w : World) (cs : Phoas.ProgContract V)
    (post : V -> stringmap V -> Phoas.prop V) (store : stringmap V)
    (Hcs : WfProgContract acc wf_V w cs)
    (Hpost : (□ (WfPost wf_V)) w post) (Hstore : WfStore wf_V w store) :
    WfProp acc wf_V w (vcg.wp LV stm cs post store).
  Proof using HLV Hpreorder Hweaken LV V World acc wf_V.
    unfold vcg.wp.
    eapply wf_exec_stm; eauto.
  Qed.

  (* contracts *)

  Lemma wf_foas_contract_to_phoas_contract (c : Foas.Contract) (w : World) :
    WfContract acc wf_V w (Phoas.foas_contract_to_phoas_contract LV c).
  Proof using HLV Hpreorder Hweaken LV V World acc wf_V.
    destruct c as [forallVar pre arg result post].
    simpl.
    (* the logic variable of the contract *)
    constructor.
    intros v w1 Hacc1 Hv.
    constructor.
    - (* precondition *)
      apply wf_foas_to_phoas.
      apply wf_store_singleton. exact Hv.
    - (* argument: evaluated in the store of the logic variable *)
      apply wf_interp_to_va_default.
      apply wf_store_singleton. exact Hv.
    - (* postcondition: the logic variable and the result are in scope *)
      intros result_v w2 Hacc2 Hresult.
      apply wf_foas_to_phoas.
      apply wf_store_union; apply wf_store_singleton.
      + eapply wf_weaken; eauto.
      + exact Hresult.
  Qed.

  Lemma wf_foas_func_contract_to_phoas_contract (c : Foas.FuncContract) (w : World) :
    WfFuncContract acc wf_V w (Phoas.foas_func_contract_to_phoas_contract LV c).
  Proof using HLV Hpreorder Hweaken LV V World acc wf_V.
    destruct c as [func c]. simpl. apply wf_foas_contract_to_phoas_contract.
  Qed.

  Lemma wf_foas_prog_contract_to_phoas_contract (cs : Foas.ProgContract) (w : World) :
    WfProgContract acc wf_V w (Phoas.foas_prog_contract_to_phoas_contract LV cs).
  Proof using HLV Hpreorder Hweaken LV V World acc wf_V.
    unfold Phoas.foas_prog_contract_to_phoas_contract.
    induction cs as [| c rest IH]; simpl; constructor; [| exact IH].
    apply wf_foas_func_contract_to_phoas_contract.
  Qed.

  Lemma wf_vc_body (whole : Phoas.ProgContract V) (func : PL.Func) (c : Phoas.Contract V) (w : World)
    (Hwhole : WfProgContract acc wf_V w whole) (Hc : WfContract acc wf_V w c) :
    WfProp acc wf_V w (vcg.vc_body LV whole func c).
  Proof using HLV Hpreorder Hweaken LV V World acc wf_V.
    revert Hwhole.
    induction Hc as [w f Hf IH | w pre arg post Hpre Harg Hpost]; intros Hwhole; simpl.
    - (* the logic variable *)
      constructor.
      intros v w1 Hacc1 Hv.
      apply IH; [exact Hacc1 | exact Hv | eapply wf_prog_contract_weaken; eauto].
    - destruct func as [functionName param body].
      constructor; [exact Hpre |].
      (* weakest precondition of the body *)
      apply wf_wp.
      + (* calls are specified by the contracts of the whole program *)
        exact Hwhole.
      + (* postcondition *)
        intros w1 Hacc1 result_v Hresult store Hstore.
        unfold vcg.ignore_map.
        apply Hpost; assumption.
      + (* initial store: the parameter is bound to the argument *)
        apply wf_store_singleton. exact Harg.
  Qed.

  Lemma wf_vc_list (whole cs : Phoas.ProgContract V) (w : World)
    (Hwhole : WfProgContract acc wf_V w whole) (Hcs : WfProgContract acc wf_V w cs) :
    WfProp acc wf_V w (vcg.vc_list LV whole cs).
  Proof using HLV Hpreorder Hweaken LV V World acc wf_V.
    induction Hcs as [| [func c] rest Hc Hrest IH]; simpl.
    - constructor.
    - constructor; [apply wf_vc_body; assumption | exact IH].
  Qed.

  Lemma wf_vc (cs : Phoas.ProgContract V) (w : World) (Hcs : WfProgContract acc wf_V w cs) :
    WfProp acc wf_V w (vcg.vc LV cs).
  Proof using HLV Hpreorder Hweaken LV V World acc wf_V.
    apply wf_vc_list; exact Hcs.
  Qed.

End Vcg.



(* ------------------------------------------------------------------ *)
(* 3.5 Translation to FOAS                                             *)
(* ------------------------------------------------------------------ *)

Lemma wf_phoas_to_foas (Γ : stringset) (p : Phoas.prop (Phoas.R PL.Arith))
  (Hp : WfProp subseteq WfReader Γ p) :
  Foas_wf.WfProp Γ (Phoas.phoas_to_foas Γ p).
Proof.
  induction Hp; cbn.
  - constructor.
  - constructor.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - (* Forall: the fresh variable is in scope in the body *)
    constructor.
    apply H0.
    + set_solver.
    + intros Γ' Hsub. constructor. set_solver.
  - (* Exists: same reasoning as Forall *)
    constructor.
    apply H0.
    + set_solver.
    + intros Γ' Hsub. constructor. set_solver.
  - (* run both readers in the current scope *)
    constructor; [apply H | apply H0]; reflexivity.
Qed.



(* ------------------------------------------------------------------ *)
(* 3.6 The generated verification condition is well-formed            *)
(* ------------------------------------------------------------------ *)

Theorem wf_vc_foas (cs : Foas.ProgContract) : Foas_wf.WfProp ∅ (vcg.vc_foas cs).
Proof.
  eapply wf_phoas_to_foas.
  apply (wf_vc set_subseteq_preorder wf_lv_reader wf_weakening_reader).
  apply (wf_foas_prog_contract_to_phoas_contract set_subseteq_preorder wf_lv_reader wf_weakening_reader).
Qed.

(* All PHOAS propositions are well-formed (meta-theoretical result that is not provable) *)
Lemma wf_all_phoas (World V : Set) (wf_V : WF World V) (acc : relation World)
  (w : World) (p : Phoas.prop V) :
  WfProp acc wf_V w p.
Proof.
Admitted.

(* the same statement, this time proven using the meta-theoretical result *)
Theorem wf_vc_foas' (cs : Foas.ProgContract) : Foas_wf.WfProp ∅ (vcg.vc_foas cs).
Proof.
  eapply wf_phoas_to_foas.
  eapply wf_all_phoas.
Qed.
