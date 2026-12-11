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

From Phoas Require Import programmingLanguage foas phoas hoas vcGen vcgWellFormed.
From Ltac2 Require Ltac2.

(* Binary logical relations for the verification condition generator: running
   it on related logic variables gives related results.
   This file mirrors vcgWellFormed.v: every [RelX]/[rel_x] here has a unary
   counterpart [WfX]/[wf_x] there, in the same order, except for the solver
   [solve_related] of Part 3. Facts about operations are its instances
   [related_x], which stand for the lemmas [wf_x] there. vcgSoundness.v uses
   the relations to prove the generator sound.

   Naming conventions:
   - relations of type [Rel World X1 X2] (and their type classes) are
     CamelCase and start with [Rel];
   - lemmas are snake_case and start with [rel_], followed by the name of the
     function they are about (e.g. [rel_vc] is about [vc]); instances of
     [Related] start with [related_] instead;
   - hypotheses are named [H...], e.g. [Hacc], [Hpost], [Hstore]. *)



(* ================================================================== *)
(* Part 1: Kripke-style relations, independent of the object language  *)
(* ================================================================== *)

(* A relation between [X1] and [X2], indexed by worlds. *)
Definition Rel (World : Set) (X1 X2 : Set) := World -> X1 -> X2 -> Prop.

(* Related values stay related when moving to a larger world. *)
Class RelWeakening {World X1 X2 : Set} (acc : relation World) (RX : Rel World X1 X2) := {
  rel_weaken : forall (w w' : World) (x1 : X1) (x2 : X2), acc w w' -> RX w x1 x2 -> RX w' x1 x2
}.

Section Kripke.
  Context {World : Set} (acc : relation World).

  (* functions map related arguments to related results *)
  Definition RelFunc {A1 A2 B1 B2 : Set} (RA : Rel World A1 A2) (RB : Rel World B1 B2) :
    Rel World (A1 -> B1) (A2 -> B2) :=
    fun w f1 f2 => forall (a1 : A1) (a2 : A2), RA w a1 a2 -> RB w (f1 a1) (f2 a2).

  (* related in every larger world *)
  Definition RelBox {A1 A2 : Set} (RA : Rel World A1 A2) : Rel World A1 A2 :=
    fun w a1 a2 => forall w', acc w w' -> RA w' a1 a2.

  Definition RelUnit : Rel World unit unit :=
    fun w u1 u2 => True.

  Inductive RelOption {A1 A2 : Set} (RA : Rel World A1 A2) (w : World) : option A1 -> option A2 -> Prop :=
    | RelNone : RelOption RA w None None
    | RelSome (a1 : A1) (a2 : A2) : RA w a1 a2 -> RelOption RA w (Some a1) (Some a2).

  Lemma rel_option_weaken {A1 A2 : Set} (RA : Rel World A1 A2) (Hweaken : RelWeakening acc RA)
    (w w' : World) (o1 : option A1) (o2 : option A2) :
    acc w w' -> RelOption RA w o1 o2 -> RelOption RA w' o1 o2.
  Proof.
    intros Hacc Ho.
    destruct Ho; constructor.
    eapply rel_weaken; eauto.
  Qed.

End Kripke.

Declare Scope rel_scope.
Delimit Scope rel_scope with rel.
Notation "A ↣ B" := (RelFunc A%rel B%rel)
  (at level 99, B at level 200, right associativity) : rel_scope.
Local Open Scope rel_scope.



(* ================================================================== *)
(* Part 2: Related PHOAS propositions and contracts                    *)
(* ================================================================== *)

(* equal values, e.g. related function contracts are about the same function *)
Definition RelEq {World X : Set} : Rel World X X :=
  fun w x1 x2 => x1 = x2.

Section Props.
  Context {World : Set} (acc : relation World).
  Variable (A1 A2 : Set) (RA : Rel World A1 A2).

  Inductive RelProp (w : World) : Phoas.prop A1 -> Phoas.prop A2 -> Prop :=
    | RelT : RelProp w (Phoas.T A1) (Phoas.T A2)
    | RelF : RelProp w (Phoas.F A1) (Phoas.F A2)
    | RelImplies {l1 r1 : Phoas.prop A1} {l2 r2 : Phoas.prop A2} :
        RelProp w l1 l2 -> RelProp w r1 r2 -> RelProp w (Phoas.Implies l1 r1) (Phoas.Implies l2 r2)
    | RelAnd {l1 r1 : Phoas.prop A1} {l2 r2 : Phoas.prop A2} :
        RelProp w l1 l2 -> RelProp w r1 r2 -> RelProp w (Phoas.And l1 r1) (Phoas.And l2 r2)
    | RelOr {l1 r1 : Phoas.prop A1} {l2 r2 : Phoas.prop A2} :
        RelProp w l1 l2 -> RelProp w r1 r2 -> RelProp w (Phoas.Or l1 r1) (Phoas.Or l2 r2)
    | RelForall {f1 : A1 -> Phoas.prop A1} {f2 : A2 -> Phoas.prop A2} :
        (forall (a1 : A1) (a2 : A2) w', acc w w' -> RA w' a1 a2 -> RelProp w' (f1 a1) (f2 a2)) ->
        RelProp w (Phoas.Forall f1) (Phoas.Forall f2)
    | RelExists {f1 : A1 -> Phoas.prop A1} {f2 : A2 -> Phoas.prop A2} :
        (forall (a1 : A1) (a2 : A2) w', acc w w' -> RA w' a1 a2 -> RelProp w' (f1 a1) (f2 a2)) ->
        RelProp w (Phoas.Exists f1) (Phoas.Exists f2)
    | RelCmp {r : Relop} {a1 b1 : A1} {a2 b2 : A2} :
        RA w a1 a2 -> RA w b1 b2 -> RelProp w (Phoas.Cmp r a1 b1) (Phoas.Cmp r a2 b2).

  Inductive RelContract (w : World) : Phoas.Contract A1 -> Phoas.Contract A2 -> Prop :=
    | RelForallC {f1 : A1 -> Phoas.Contract A1} {f2 : A2 -> Phoas.Contract A2} :
        (forall (a1 : A1) (a2 : A2) w', acc w w' -> RA w' a1 a2 -> RelContract w' (f1 a1) (f2 a2)) ->
        RelContract w (Phoas.ForallC f1) (Phoas.ForallC f2)
    | RelHoareTriple {pre1 : Phoas.prop A1} {pre2 : Phoas.prop A2}
        {arg1 : A1} {arg2 : A2} {post1 : A1 -> Phoas.prop A1} {post2 : A2 -> Phoas.prop A2} :
        RelProp w pre1 pre2 ->
        RA w arg1 arg2 ->
        (forall (result1 : A1) (result2 : A2) w', acc w w' -> RA w' result1 result2 ->
          RelProp w' (post1 result1) (post2 result2)) ->
        RelContract w (Phoas.HoareTriple pre1 arg1 post1) (Phoas.HoareTriple pre2 arg2 post2).

  (* related function contracts are about the same function *)
  Inductive RelFuncContract (w : World) : Phoas.FuncContract A1 -> Phoas.FuncContract A2 -> Prop :=
    | RelMkFuncContract {func : PL.Func} {c1 : Phoas.Contract A1} {c2 : Phoas.Contract A2} :
        RelContract w c1 c2 ->
        RelFuncContract w (Phoas.MkFuncContract func c1) (Phoas.MkFuncContract func c2).

  (* related program contracts relate their function contracts one by one *)
  Definition RelProgContract (w : World) : Phoas.ProgContract A1 -> Phoas.ProgContract A2 -> Prop :=
    List.Forall2 (RelFuncContract w).

End Props.



(* ================================================================== *)
(* Part 3: A solver for relatedness goals                              *)
(* ================================================================== *)

(* [solve_related] proves goals [R w x1 x2], like katamaran's solver of the
   same name. *)

(* ------------------------------------------------------------------ *)
(* 3.1 Facts                                                           *)
(* ------------------------------------------------------------------ *)

(* Operations are related at function relations [RA ↣ RB]; the solver peels
   their arguments. *)
#[mode = "- - - - - ! !"]
Class Related {World X1 X2 : Set} (R : Rel World X1 X2) (w : World) (x1 : X1) (x2 : X2) : Prop :=
  related : R w x1 x2.

(* so that instance search does not unfold them *)
#[global] Typeclasses Opaque RelFunc RelBox RelUnit RelEq RelProgContract.

Section Rules.
  Context {World : Set} (acc : relation World).

  #[export] Instance related_unit (w : World) (u1 u2 : unit) :
    Related RelUnit w u1 u2.
  Proof. exact I. Qed.

  #[export] Instance related_eq {X : Set} (w : World) (x : X) :
    Related RelEq w x x.
  Proof. reflexivity. Qed.

  #[export] Instance related_none {A1 A2 : Set} (RA : Rel World A1 A2) (w : World) :
    Related (RelOption RA) w None None.
  Proof. constructor. Qed.

  #[export] Instance related_some {A1 A2 : Set} (RA : Rel World A1 A2) (w : World) :
    Related (RA ↣ RelOption RA) w (@Some A1) (@Some A2).
  Proof. repeat intro; constructor; firstorder. Qed.

  Context {A1 A2 : Set} (RA : Rel World A1 A2) (w : World).

  #[export] Instance related_T : Related (RelProp acc RA) w (Phoas.T A1) (Phoas.T A2).
  Proof. constructor. Qed.

  #[export] Instance related_F : Related (RelProp acc RA) w (Phoas.F A1) (Phoas.F A2).
  Proof. constructor. Qed.

  #[export] Instance related_implies :
    Related (RelProp acc RA ↣ RelProp acc RA ↣ RelProp acc RA) w (@Phoas.Implies A1) (@Phoas.Implies A2).
  Proof. repeat intro; constructor; firstorder. Qed.

  #[export] Instance related_and :
    Related (RelProp acc RA ↣ RelProp acc RA ↣ RelProp acc RA) w (@Phoas.And A1) (@Phoas.And A2).
  Proof. repeat intro; constructor; firstorder. Qed.

  #[export] Instance related_or :
    Related (RelProp acc RA ↣ RelProp acc RA ↣ RelProp acc RA) w (@Phoas.Or A1) (@Phoas.Or A2).
  Proof. repeat intro; constructor; firstorder. Qed.

  #[export] Instance related_forall :
    Related (RelBox acc (RA ↣ RelProp acc RA) ↣ RelProp acc RA) w (@Phoas.Forall A1) (@Phoas.Forall A2).
  Proof. repeat intro; constructor; firstorder. Qed.

  #[export] Instance related_exists :
    Related (RelBox acc (RA ↣ RelProp acc RA) ↣ RelProp acc RA) w (@Phoas.Exists A1) (@Phoas.Exists A2).
  Proof. repeat intro; constructor; firstorder. Qed.

  #[export] Instance related_cmp (r : Relop) :
    Related (RA ↣ RA ↣ RelProp acc RA) w (@Phoas.Cmp A1 r) (@Phoas.Cmp A2 r).
  Proof. repeat intro; constructor; firstorder. Qed.

  #[export] Instance related_forallC :
    Related (RelBox acc (RA ↣ RelContract acc RA) ↣ RelContract acc RA) w
      (@Phoas.ForallC A1) (@Phoas.ForallC A2).
  Proof. repeat intro; constructor; firstorder. Qed.

  #[export] Instance related_hoareTriple :
    Related (RelProp acc RA ↣ RA ↣ RelBox acc (RA ↣ RelProp acc RA) ↣ RelContract acc RA) w
      (@Phoas.HoareTriple A1) (@Phoas.HoareTriple A2).
  Proof. repeat intro; constructor; firstorder. Qed.

  #[export] Instance related_mkFuncContract :
    Related (RelEq ↣ RelContract acc RA ↣ RelFuncContract acc RA) w
      (@Phoas.MkFuncContract A1) (@Phoas.MkFuncContract A2).
  Proof.
    intros func1 func2 Hfunc c1 c2 Hc. unfold RelEq in Hfunc. subst func2.
    constructor. exact Hc.
  Qed.

  #[export] Instance related_nil :
    Related (RelProgContract acc RA) w (@nil (Phoas.FuncContract A1)) (@nil (Phoas.FuncContract A2)).
  Proof. constructor. Qed.

  #[export] Instance related_cons :
    Related (RelFuncContract acc RA ↣ RelProgContract acc RA ↣ RelProgContract acc RA) w
      (@cons (Phoas.FuncContract A1)) (@cons (Phoas.FuncContract A2)).
  Proof. intros c1 c2 Hc cs1 cs2 Hcs. constructor; assumption. Qed.

End Rules.

#[export] Instance rel_weakening_unit {World : Set} (acc : relation World) :
  RelWeakening acc RelUnit.
Proof. constructor. intros. exact I. Qed.

#[export] Instance rel_weakening_option {World A1 A2 : Set} (acc : relation World)
  (RA : Rel World A1 A2) {Hweaken : RelWeakening acc RA} :
  RelWeakening acc (RelOption RA).
Proof. constructor. intros w w' o1 o2. apply rel_option_weaken. exact Hweaken. Qed.

#[export] Instance rel_weakening_box {World A1 A2 : Set} (acc : relation World) {Htrans : Transitive acc}
  (RA : Rel World A1 A2) :
  RelWeakening acc (RelBox acc RA).
Proof.
  constructor. intros w w' a1 a2 Hacc Ha w'' Hacc'.
  apply Ha. etransitivity; eassumption.
Qed.



(* related propositions and contracts stay related in larger worlds *)
#[export] Instance rel_weakening_prop {World A1 A2 : Set} (acc : relation World) {Htrans : Transitive acc}
  (RA : Rel World A1 A2) {Hweaken : RelWeakening acc RA} :
  RelWeakening acc (RelProp acc RA).
Proof.
  constructor. intros w w' p1 p2 Hacc Hp. revert w' Hacc.
  induction Hp as [w | w | w l1 r1 l2 r2 Hl IHl Hr IHr | w l1 r1 l2 r2 Hl IHl Hr IHr
                  | w l1 r1 l2 r2 Hl IHl Hr IHr | w f1 f2 Hf IH | w f1 f2 Hf IH
                  | w r a1 b1 a2 b2 Ha Hb]; intros w' Hacc.
  - constructor.
  - constructor.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor. intros x1 x2 w1 Hacc1 Hx. apply Hf; [etransitivity; eassumption | exact Hx].
  - constructor. intros x1 x2 w1 Hacc1 Hx. apply Hf; [etransitivity; eassumption | exact Hx].
  - constructor; eapply rel_weaken; eassumption.
Qed.

#[export] Instance rel_weakening_contract {World A1 A2 : Set} (acc : relation World) {Htrans : Transitive acc}
  (RA : Rel World A1 A2) {Hweaken : RelWeakening acc RA} :
  RelWeakening acc (RelContract acc RA).
Proof.
  constructor. intros w w' c1 c2 Hacc Hc. revert w' Hacc.
  induction Hc as [w f1 f2 Hf IH | w pre1 pre2 arg1 arg2 post1 post2 Hpre Harg Hpost];
    intros w' Hacc; constructor.
  - intros x1 x2 w1 Hacc1 Hx. apply Hf; [etransitivity; eassumption | exact Hx].
  - eapply rel_weaken; eassumption.
  - eapply rel_weaken; eassumption.
  - intros r1 r2 w1 Hacc1 Hr. apply Hpost; [etransitivity; eassumption | exact Hr].
Qed.

#[export] Instance rel_weakening_func_contract {World A1 A2 : Set} (acc : relation World) {Htrans : Transitive acc}
  (RA : Rel World A1 A2) {Hweaken : RelWeakening acc RA} :
  RelWeakening acc (RelFuncContract acc RA).
Proof.
  constructor. intros w w' c1 c2 Hacc [func d1 d2 Hd].
  constructor. eapply rel_weaken; eassumption.
Qed.

#[export] Instance rel_weakening_prog_contract {World A1 A2 : Set} (acc : relation World) {Htrans : Transitive acc}
  (RA : Rel World A1 A2) {Hweaken : RelWeakening acc RA} :
  RelWeakening acc (RelProgContract acc RA).
Proof.
  constructor. intros w w' cs1 cs2 Hacc Hcs.
  induction Hcs; constructor; [eapply rel_weaken |]; eassumption.
Qed.



(* ------------------------------------------------------------------ *)
(* 3.2 Kernel                                                          *)
(* ------------------------------------------------------------------ *)

Lemma rel_app {World A1 A2 B1 B2 : Set} {RA : Rel World A1 A2} {RB : Rel World B1 B2}
  {w : World} {f1 : A1 -> B1} {f2 : A2 -> B2} {a1 : A1} {a2 : A2} :
  (RA ↣ RB) w f1 f2 -> RA w a1 a2 -> RB w (f1 a1) (f2 a2).
Proof. intros Hf Ha. exact (Hf a1 a2 Ha). Qed.

Lemma rel_box_elim {World A1 A2 : Set} {acc : relation World} {RA : Rel World A1 A2}
  {w w' : World} {a1 : A1} {a2 : A2} :
  RelBox acc RA w a1 a2 -> acc w w' -> RA w' a1 a2.
Proof. intros Ha Hacc. exact (Ha w' Hacc). Qed.

Lemma rel_option_elim {World A1 A2 : Set} {RA : Rel World A1 A2} {w : World}
  {o1 : option A1} {o2 : option A2} {P : Prop} :
  RelOption RA w o1 o2 -> (RelOption RA w o1 o2 -> P) -> P.
Proof. intros Ho HP. exact (HP Ho). Qed.



(* ------------------------------------------------------------------ *)
(* 3.3 Tactics                                                         *)
(* ------------------------------------------------------------------ *)

Module RelSolver.
  Import Ltac2.Ltac2.

  Ltac2 nrefine0 (c : preterm) : unit :=
    ltac1:(c |- notypeclasses refine c) (Ltac1.of_preterm c).
  Ltac2 Notation "nrefine" c(preterm) := nrefine0 c.

  Ltac2 rrefine0 (c : preterm) : unit :=
    ltac1:(c |- refine c) (Ltac1.of_preterm c).
  Ltac2 Notation "rrefine" c(preterm) := rrefine0 c.

  Ltac2 guard (b : bool) : unit :=
    if b then () else Control.zero Match_failure.

  Ltac2 rec rel_acc () : unit :=
    lazy_match! goal with
    | [ |- ?_acc ?_w ?_w ] => reflexivity
    | [ |- ?_acc ?w1 _ ] =>
        first
          [ assumption
          | match! goal with
            | [ h : ?_acc ?_w1 ?w2 |- ?_acc ?_w1 _ ] =>
                guard (Bool.neg (Constr.equal w1 w2));
                rrefine (transitivity $hyp:h _); rel_acc ()
            end ]
    end.

  (* any relation, since the goal's may still be an evar *)
  Ltac2 rel_hyp () : unit :=
    match! goal with
    | [ h : ?r' ?w' ?_x1 ?_x2 |- _ ?w ?_x1 ?_x2 ] =>
        first
          [ exact $hyp:h
          | rrefine (rel_weaken (RX := $r') $w' $w _ _ _ $hyp:h); rel_acc ()
          | rrefine (rel_box_elim $hyp:h _); rel_acc () ]
    | [ h : forall _, _ |- _ ] => let c := Control.hyp h in eapply $c
    end.

  Ltac2 rel_intro () : unit :=
    lazy_match! goal with
    | [ |- RelFunc _ _ _ _ _ ] => intros ?a ?a ?Ha
    | [ |- RelBox _ _ _ _ _ ] => intros ?w ?Hacc
    end.

  Ltac2 rel_rule () : unit :=
    lazy_match! goal with
    | [ |- ?r ?w ?x1 ?x2 ] => nrefine (@related _ _ _ $r $w $x1 $x2 _);
        solve [ Std.typeclasses_eauto None None None ]
    end.

  Ltac2 rel_unfold () : unit :=
    lazy_match! goal with
    | [ |- ?r ?w ?x1 ?x2 ] =>
        let r' := Std.eval_red r in
        lazy_match! r' with
        | RelFunc _ _ => ()
        | RelBox _ _ => ()
        end;
        change ($r' $w $x1 $x2)
    end.

  (* [rel_fun] only uses steps that determine [?RA] in [?RA ↣ R] *)
  Ltac2 rec rel_peel () : unit :=
    lazy_match! goal with
    | [ |- _ _ (?f1 _) (?f2 _) ] =>
        nrefine (rel_app (f1 := $f1) (f2 := $f2) _ _) > [ rel_fun () | ]
    end
  with rel_fun () : unit := first [ rel_hyp () | rel_rule () | rel_peel () ]

  with rel_destruct () : unit :=
    lazy_match! goal with
    | [ |- _ _ (match ?o1 with _ => _ end) (match ?o2 with _ => _ end) ] =>
        nrefine (rel_option_elim (o1 := $o1) (o2 := $o2) _ _) >
          [ rel_solve ()
          | let ho := Fresh.in_goal @Ho in
            intros $ho; let h := Control.hyp ho in destruct $h ]
    end

  (* facts for whole values before peeling; unfolding last *)
  with rel_step () : unit :=
    lazy_match! goal with
    | [ |- Related _ _ _ _ ] => unfold Related
    | [ |- _ _ _ _ ] =>
        first
          [ rel_destruct () | rel_hyp () | rel_intro () | rel_rule () | rel_peel () | rel_unfold () ]
    end

  with rel_solve () : unit := solve [ rel_step (); repeat (rel_step ()) ].

  (* leaves the goals it cannot prove *)
  Ltac2 solve_related () : unit := repeat (rel_step ()).

End RelSolver.

Ltac solve_related := ltac2:(RelSolver.solve_related ()).



(* ================================================================== *)
(* Part 4: Object-language specific relations                          *)
(* ================================================================== *)

(* ------------------------------------------------------------------ *)
(* 4.1 Logic variables and stores                                      *)
(* ------------------------------------------------------------------ *)

(* the operations of logic variables preserve relatedness *)
Class RelLogicalValue {World V1 V2 : Set} (LV1 : Phoas.LogicalValue V1) (LV2 : Phoas.LogicalValue V2)
  (RV : Rel World V1 V2) := {
  rel_lit : forall w n, RV w (LV1.(Phoas.lit) n) (LV2.(Phoas.lit) n);
  rel_add : forall w a1 a2 b1 b2, RV w a1 a2 -> RV w b1 b2 ->
            RV w (LV1.(Phoas.add) a1 b1) (LV2.(Phoas.add) a2 b2);
  rel_sub : forall w a1 a2 b1 b2, RV w a1 a2 -> RV w b1 b2 ->
            RV w (LV1.(Phoas.sub) a1 b1) (LV2.(Phoas.sub) a2 b2);
  rel_mul : forall w a1 a2 b1 b2, RV w a1 a2 -> RV w b1 b2 ->
            RV w (LV1.(Phoas.mul) a1 b1) (LV2.(Phoas.mul) a2 b2)
}.

#[export] Instance related_lit {World V1 V2 : Set} {LV1 : Phoas.LogicalValue V1}
  {LV2 : Phoas.LogicalValue V2} {RV : Rel World V1 V2} {HLV : RelLogicalValue LV1 LV2 RV}
  (w : World) (n : PL.Value) :
  Related RV w (LV1.(Phoas.lit) n) (LV2.(Phoas.lit) n) := rel_lit (RV := RV) w n.

#[export] Instance related_add {World V1 V2 : Set} {LV1 : Phoas.LogicalValue V1}
  {LV2 : Phoas.LogicalValue V2} {RV : Rel World V1 V2} {HLV : RelLogicalValue LV1 LV2 RV}
  (w : World) :
  Related (RV ↣ RV ↣ RV) w (@Phoas.add V1 LV1) (@Phoas.add V2 LV2).
Proof. intros a1 a2 Ha b1 b2 Hb. apply rel_add; assumption. Qed.

#[export] Instance related_sub {World V1 V2 : Set} {LV1 : Phoas.LogicalValue V1}
  {LV2 : Phoas.LogicalValue V2} {RV : Rel World V1 V2} {HLV : RelLogicalValue LV1 LV2 RV}
  (w : World) :
  Related (RV ↣ RV ↣ RV) w (@Phoas.sub V1 LV1) (@Phoas.sub V2 LV2).
Proof. intros a1 a2 Ha b1 b2 Hb. apply rel_sub; assumption. Qed.

#[export] Instance related_mul {World V1 V2 : Set} {LV1 : Phoas.LogicalValue V1}
  {LV2 : Phoas.LogicalValue V2} {RV : Rel World V1 V2} {HLV : RelLogicalValue LV1 LV2 RV}
  (w : World) :
  Related (RV ↣ RV ↣ RV) w (@Phoas.mul V1 LV1) (@Phoas.mul V2 LV2).
Proof. intros a1 a2 Ha b1 b2 Hb. apply rel_mul; assumption. Qed.

(* every variable is bound in both stores or in neither, to related values *)
Definition RelStore {World V1 V2 : Set} (RV : Rel World V1 V2) :
  Rel World (stringmap V1) (stringmap V2) :=
  fun w store1 store2 => forall x, RelOption RV w (store1 !! x) (store2 !! x).



(* ------------------------------------------------------------------ *)
(* 4.2 Concrete worlds: stores of values                               *)
(* ------------------------------------------------------------------ *)

(* a value and an expression that evaluates to it in Γ *)
Inductive RelArith (Γ : stringmap PL.Value) : PL.Value -> PL.Arith -> Prop :=
  | RelLit n :
      RelArith Γ n (PL.Lit n)
  | RelVar x v :
      Γ !! x = Some v -> RelArith Γ v (PL.Var x)
  | RelAdd v1 v2 a1 a2 :
      RelArith Γ v1 a1 -> RelArith Γ v2 a2 -> RelArith Γ (Z.add v1 v2) (PL.Add a1 a2)
  | RelSub v1 v2 a1 a2 :
      RelArith Γ v1 a1 -> RelArith Γ v2 a2 -> RelArith Γ (Z.sub v1 v2) (PL.Sub a1 a2)
  | RelMul v1 v2 a1 a2 :
      RelArith Γ v1 a1 -> RelArith Γ v2 a2 -> RelArith Γ (Z.mul v1 v2) (PL.Mul a1 a2).

(* Relating values to readers [R PL.Arith]: in every larger store, the reader,
   run in the scope of that store, gives an expression related to the value.
   Quantifying over larger stores makes [RelReader] closed under weakening. *)
Definition RelReader : Rel (stringmap PL.Value) PL.Value (Phoas.R PL.Arith) :=
  fun Γ v m => forall Γ', Γ ⊆ Γ' -> RelArith Γ' v (m (dom Γ')).

Lemma rel_lit_arith (Γ : stringmap PL.Value) (n : PL.Value) :
  RelArith Γ (Phoas.valueLogicalValue.(Phoas.lit) n) (Phoas.arithLogicalValue.(Phoas.lit) n).
Proof.
  constructor.
Qed.

Lemma rel_add_arith (Γ : stringmap PL.Value) (a1 : PL.Value) (a2 : PL.Arith) (b1 : PL.Value) (b2 : PL.Arith) :
  RelArith Γ a1 a2 -> RelArith Γ b1 b2 ->
  RelArith Γ (Phoas.valueLogicalValue.(Phoas.add) a1 b1) (Phoas.arithLogicalValue.(Phoas.add) a2 b2).
Proof.
  intros Ha Hb.
  constructor; assumption.
Qed.

Lemma rel_sub_arith (Γ : stringmap PL.Value) (a1 : PL.Value) (a2 : PL.Arith) (b1 : PL.Value) (b2 : PL.Arith) :
  RelArith Γ a1 a2 -> RelArith Γ b1 b2 ->
  RelArith Γ (Phoas.valueLogicalValue.(Phoas.sub) a1 b1) (Phoas.arithLogicalValue.(Phoas.sub) a2 b2).
Proof. intros Ha Hb. constructor; assumption. Qed.

Lemma rel_mul_arith (Γ : stringmap PL.Value) (a1 : PL.Value) (a2 : PL.Arith) (b1 : PL.Value) (b2 : PL.Arith) :
  RelArith Γ a1 a2 -> RelArith Γ b1 b2 ->
  RelArith Γ (Phoas.valueLogicalValue.(Phoas.mul) a1 b1) (Phoas.arithLogicalValue.(Phoas.mul) a2 b2).
Proof. intros Ha Hb. constructor; assumption. Qed.

#[export] Instance rel_lv_arith : RelLogicalValue Phoas.valueLogicalValue Phoas.arithLogicalValue RelArith := {
  rel_lit := rel_lit_arith;
  rel_add := rel_add_arith;
  rel_sub := rel_sub_arith;
  rel_mul := rel_mul_arith
}.

Lemma rel_weaken_arith (Γ Γ' : stringmap PL.Value) (v : PL.Value) (a : PL.Arith) :
  Γ ⊆ Γ' -> RelArith Γ v a -> RelArith Γ' v a.
Proof.
  intros Hsub Ha.
  induction Ha.
  - constructor.
  - (* a lookup that succeeds in Γ also succeeds in the larger Γ' *)
    constructor. eapply lookup_weaken; eassumption.
  - constructor; assumption.
  - constructor; assumption.
  - constructor; assumption.
Qed.

#[export] Instance rel_weakening_arith : RelWeakening subseteq RelArith := {
  rel_weaken := rel_weaken_arith
}.

Lemma rel_lit_reader (Γ : stringmap PL.Value) (n : PL.Value) :
  RelReader Γ (Phoas.valueLogicalValue.(Phoas.lit) n) (Phoas.R_logicVariable.(Phoas.lit) n).
Proof.
  intros Γ' Hsub.
  constructor.
Qed.

Lemma rel_add_reader (Γ : stringmap PL.Value) (a1 : PL.Value) (a2 : Phoas.R PL.Arith) (b1 : PL.Value) (b2 : Phoas.R PL.Arith) :
  RelReader Γ a1 a2 -> RelReader Γ b1 b2 ->
  RelReader Γ (Phoas.valueLogicalValue.(Phoas.add) a1 b1) (Phoas.R_logicVariable.(Phoas.add) a2 b2).
Proof.
  intros Ha Hb Γ' Hsub.
  constructor; [apply Ha | apply Hb]; exact Hsub.
Qed.

Lemma rel_sub_reader (Γ : stringmap PL.Value) (a1 : PL.Value) (a2 : Phoas.R PL.Arith) (b1 : PL.Value) (b2 : Phoas.R PL.Arith) :
  RelReader Γ a1 a2 -> RelReader Γ b1 b2 ->
  RelReader Γ (Phoas.valueLogicalValue.(Phoas.sub) a1 b1) (Phoas.R_logicVariable.(Phoas.sub) a2 b2).
Proof. intros Ha Hb Γ' Hsub. constructor; [apply Ha | apply Hb]; exact Hsub. Qed.

Lemma rel_mul_reader (Γ : stringmap PL.Value) (a1 : PL.Value) (a2 : Phoas.R PL.Arith) (b1 : PL.Value) (b2 : Phoas.R PL.Arith) :
  RelReader Γ a1 a2 -> RelReader Γ b1 b2 ->
  RelReader Γ (Phoas.valueLogicalValue.(Phoas.mul) a1 b1) (Phoas.R_logicVariable.(Phoas.mul) a2 b2).
Proof. intros Ha Hb Γ' Hsub. constructor; [apply Ha | apply Hb]; exact Hsub. Qed.

#[export] Instance rel_lv_reader : RelLogicalValue Phoas.valueLogicalValue Phoas.R_logicVariable RelReader := {
  rel_lit := rel_lit_reader;
  rel_add := rel_add_reader;
  rel_sub := rel_sub_reader;
  rel_mul := rel_mul_reader
}.

(* [RelReader] is closed under weakening by construction *)
Lemma rel_weaken_reader (Γ Γ' : stringmap PL.Value) (v : PL.Value) (m : Phoas.R PL.Arith) :
  Γ ⊆ Γ' -> RelReader Γ v m -> RelReader Γ' v m.
Proof.
  intros Hsub Hm Γ'' Hsub'.
  apply Hm. etransitivity; eassumption.
Qed.

#[export] Instance rel_weakening_reader : RelWeakening subseteq RelReader := {
  rel_weaken := rel_weaken_reader
}.



(* ------------------------------------------------------------------ *)
(* 4.3 HOAS and FOAS propositions                                      *)
(* ------------------------------------------------------------------ *)

(* a HOAS and a FOAS proposition that say the same thing in store Γ *)
Inductive RelHoasFoas : Rel (stringmap PL.Value) Hoas.prop Foas.prop :=
  | RhfT Γ : RelHoasFoas Γ Hoas.T Foas.T
  | RhfF Γ : RelHoasFoas Γ Hoas.F Foas.F
  | RhfImplies Γ l1 r1 l2 r2 :
      RelHoasFoas Γ l1 l2 -> RelHoasFoas Γ r1 r2 ->
      RelHoasFoas Γ (Hoas.Implies l1 r1) (Foas.Implies l2 r2)
  | RhfAnd Γ l1 r1 l2 r2 :
      RelHoasFoas Γ l1 l2 -> RelHoasFoas Γ r1 r2 ->
      RelHoasFoas Γ (Hoas.And l1 r1) (Foas.And l2 r2)
  | RhfOr Γ l1 r1 l2 r2 :
      RelHoasFoas Γ l1 l2 -> RelHoasFoas Γ r1 r2 ->
      RelHoasFoas Γ (Hoas.Or l1 r1) (Foas.Or l2 r2)
  | RhfForall Γ (f : PL.Value -> Hoas.prop) (x : string) (body : Foas.prop) :
      (forall v, RelHoasFoas (<[x := v]> Γ) (f v) body) ->
      RelHoasFoas Γ (Hoas.Forall f) (Foas.Forall x body)
  | RhfExists Γ (f : PL.Value -> Hoas.prop) (x : string) (body : Foas.prop) :
      (forall v, RelHoasFoas (<[x := v]> Γ) (f v) body) ->
      RelHoasFoas Γ (Hoas.Exists f) (Foas.Exists x body)
  | RhfCmp Γ r (a1 : PL.Value) (a2 : PL.Arith) (b1 : PL.Value) (b2 : PL.Arith) :
      RelArith Γ a1 a2 -> RelArith Γ b1 b2 ->
      RelHoasFoas Γ (Hoas.Cmp r a1 b1) (Foas.Cmp r a2 b2).



(* ------------------------------------------------------------------ *)
(* 4.4 Translation from FOAS and the verification condition generator  *)
(* ------------------------------------------------------------------ *)

Section Vcg.
  Variable (World : Set) (acc : relation World) (Hpreorder : PreOrder acc).
  Variable (V1 V2 : Set) (RV : Rel World V1 V2)
           (LV1 : Phoas.LogicalValue V1) (LV2 : Phoas.LogicalValue V2).
  Variable (HLV : RelLogicalValue LV1 LV2 RV) (Hweaken : RelWeakening acc RV).

  (* worlds only grow: [acc] is reflexive and transitive *)
  #[local] Hint Extern 1 (acc _ _) => reflexivity : core.
  #[local] Hint Extern 2 (acc _ _) => (etransitivity; eassumption) : core.

  Notation "□ A" := (RelBox acc A%rel) (at level 50, A at level 9) : rel_scope.

  (* a chain of growing worlds: acc w0 w1, acc w1 w2, ... gives acc w0 wn *)
  Local Ltac grow := repeat first [ eassumption | reflexivity | (etransitivity; [eassumption |]) ].
  (* stores *)

  #[export] Instance rel_weakening_store : RelWeakening acc (RelStore RV).
  Proof using Hweaken.
    constructor. intros w w' store1 store2 Hacc Hstore x.
    eapply rel_option_weaken; eauto.
  Qed.

  #[export] Instance related_store_empty (w : World) :
    Related (RelStore RV) w ∅ ∅.
  Proof. intros x. rewrite !lookup_empty. constructor. Qed.

  #[export] Instance related_store_singleton (w : World) (x : string) :
    Related (RV ↣ RelStore RV) w (@singletonM string V1 (stringmap V1) _ x)
      (@singletonM string V2 (stringmap V2) _ x).
  Proof.
    intros v1 v2 Hv y.
    destruct (decide (y = x)) as [-> | Hne].
    - rewrite !lookup_singleton_eq. constructor. exact Hv.
    - rewrite !lookup_singleton_ne by congruence. constructor.
  Qed.

  #[export] Instance related_store_insert (w : World) (x : string) :
    Related (RV ↣ RelStore RV ↣ RelStore RV) w (@insert string V1 (stringmap V1) _ x)
      (@insert string V2 (stringmap V2) _ x).
  Proof.
    intros v1 v2 Hv store1 store2 Hstore y.
    destruct (decide (y = x)) as [-> | Hne].
    - rewrite !lookup_insert_eq. constructor. exact Hv.
    - rewrite !lookup_insert_ne by congruence. apply Hstore.
  Qed.

  #[export] Instance related_store_delete (w : World) (x : string) :
    Related (RelStore RV ↣ RelStore RV) w (@delete string (stringmap V1) _ x)
      (@delete string (stringmap V2) _ x).
  Proof.
    intros store1 store2 Hstore y.
    destruct (decide (y = x)) as [-> | Hne].
    - rewrite !lookup_delete_eq. constructor.
    - rewrite !lookup_delete_ne by congruence. apply Hstore.
  Qed.

  #[export] Instance related_store_union (w : World) :
    Related (RelStore RV ↣ RelStore RV ↣ RelStore RV) w (@union (stringmap V1) _)
      (@union (stringmap V2) _).
  Proof.
    intros store1 store2 Hstore store1' store2' Hstore' x.
    rewrite !lookup_union.
    destruct (Hstore x); destruct (Hstore' x); constructor; assumption.
  Qed.

  #[export] Instance related_store_lookup (w : World) (x : string) :
    Related (RelStore RV ↣ RelOption RV) w (@lookup string V1 (stringmap V1) _ x)
      (@lookup string V2 (stringmap V2) _ x).
  Proof. intros store1 store2 Hstore. apply Hstore. Qed.

  (* translation from FOAS *)

  #[export] Instance related_interp_to_va_default (a : PL.Arith) (w : World) :
    Related (RelStore RV ↣ RV) w (Phoas.interp_to_va_default LV1 a) (Phoas.interp_to_va_default LV2 a).
  Proof using HLV. induction a; simpl; solve_related. Qed.

  #[export] Instance related_interp_to_va_crash (a : PL.Arith) (w : World) :
    Related (RelStore RV ↣ RelOption RV) w (Phoas.interp_to_va_crash LV1 a) (Phoas.interp_to_va_crash LV2 a).
  Proof using HLV. induction a; simpl; solve_related. Qed.

  #[export] Instance related_foas_to_phoas (p : Foas.prop) :
    forall w, Related (RelStore RV ↣ RelProp acc RV) w (Phoas.foas_to_phoas LV1 p) (Phoas.foas_to_phoas LV2 p).
  Proof using HLV Hweaken. induction p; intros w; simpl; solve_related. Qed.

  (* the store monad *)

  Definition RelPost {A1 A2 : Set} (RA : Rel World A1 A2) :
    Rel World (A1 -> stringmap V1 -> Phoas.prop V1) (A2 -> stringmap V2 -> Phoas.prop V2) :=
    RA ↣ RelStore RV ↣ RelProp acc RV.

  Definition RelWstore {A1 A2 : Set} (RA : Rel World A1 A2) :
    Rel World (vcg.Wstore V1 A1) (vcg.Wstore V2 A2) :=
    (□ (RelPost RA)) ↣ RelStore RV ↣ RelProp acc RV.

  #[local] Typeclasses Opaque RelPost RelWstore.

  #[export] Instance related_ret {A1 A2 : Set} (RA : Rel World A1 A2) (w : World) :
    Related (RA ↣ RelWstore RA) w (@vcg.ret V1 A1) (@vcg.ret V2 A2).
  Proof using Hpreorder. unfold vcg.ret. solve_related. Qed.

  #[export] Instance related_run {A1 A2 : Set} (RA : Rel World A1 A2) (w : World) :
    Related (RelWstore RA ↣ □ (RelPost RA) ↣ RelStore RV ↣ RelProp acc RV) w (@vcg.run V1 A1) (@vcg.run V2 A2).
  Proof. intros m1 m2 Hm. exact Hm. Qed.

  #[export] Instance related_bind {A1 A2 B1 B2 : Set} (RA : Rel World A1 A2) (RB : Rel World B1 B2)
    (w : World) :
    Related (RelWstore RA ↣ □ (RA ↣ RelWstore RB) ↣ RelWstore RB) w
      (@vcg.bind V1 A1 B1) (@vcg.bind V2 A2 B2).
  Proof using Hpreorder.
    (* first run m, then run k on its result *)
    unfold vcg.bind. solve_related.
  Qed.

  #[export] Instance related_lookupWstore (w : World) (x : string) :
    Related (RelWstore RV) w (vcg.lookupWstore x) (vcg.lookupWstore x).
  Proof using Hpreorder. unfold vcg.lookupWstore. solve_related. Qed.

  #[export] Instance related_lookupWstore_safe (w : World) (x : string) :
    Related (RelWstore (RelOption RV)) w (vcg.lookupWstore_safe x) (vcg.lookupWstore_safe x).
  Proof using Hpreorder. unfold vcg.lookupWstore_safe. solve_related. Qed.

  #[export] Instance related_insertWstore (w : World) (x : string) :
    Related (RV ↣ RelWstore RelUnit) w (@vcg.insertWstore V1 x) (@vcg.insertWstore V2 x).
  Proof using Hpreorder. unfold vcg.insertWstore. solve_related. Qed.

  #[export] Instance related_deleteWstore (w : World) (x : string) :
    Related (RelWstore RelUnit) w (vcg.deleteWstore x) (vcg.deleteWstore x).
  Proof using Hpreorder. unfold vcg.deleteWstore. solve_related. Qed.

  #[export] Instance related_restoreWstore (w : World) (x : string) :
    Related (RelOption RV ↣ RelWstore RelUnit) w (@vcg.restoreWstore V1 x) (@vcg.restoreWstore V2 x).
  Proof using Hpreorder. unfold vcg.restoreWstore. solve_related. Qed.

  #[export] Instance related_assumeWstore (w : World) :
    Related (RelProp acc RV ↣ RelWstore RelUnit) w (@vcg.assumeWstore V1) (@vcg.assumeWstore V2).
  Proof using Hpreorder. unfold vcg.assumeWstore. solve_related. Qed.

  #[export] Instance related_assertWstore (w : World) :
    Related (RelProp acc RV ↣ RelWstore RelUnit) w (@vcg.assertWstore V1) (@vcg.assertWstore V2).
  Proof using Hpreorder. unfold vcg.assertWstore. solve_related. Qed.

  #[export] Instance related_angelic (w : World) :
    Related (RelWstore RV) w (@vcg.angelic V1) (@vcg.angelic V2).
  Proof using Hpreorder Hweaken. unfold vcg.angelic. solve_related. Qed.

  #[export] Instance related_demonic (w : World) :
    Related (RelWstore RV) w (@vcg.demonic V1) (@vcg.demonic V2).
  Proof using Hpreorder Hweaken. unfold vcg.demonic. solve_related. Qed.

  #[export] Instance related_demonicWstore {A1 A2 : Set} (RA : Rel World A1 A2) (w : World) :
    Related (RelWstore RA ↣ RelWstore RA ↣ RelWstore RA) w
      (@vcg.demonicWstore V1 A1) (@vcg.demonicWstore V2 A2).
  Proof. unfold vcg.demonicWstore. solve_related. Qed.

  (* the verification condition generator *)

  #[export] Instance related_exec_arith (a : PL.Arith) :
    forall w, Related (RelWstore RV) w (vcg.exec_arith LV1 a) (vcg.exec_arith LV2 a).
  Proof using HLV Hpreorder Hweaken. induction a; intros w; simpl; solve_related. Qed.

  #[export] Instance related_exec_call (w : World) :
    Related (RV ↣ RelContract acc RV ↣ RelWstore RV) w (@vcg.exec_call V1) (@vcg.exec_call V2).
  Proof using HLV Hpreorder Hweaken.
    intros inp1 inp2 Hinp c1 c2 Hc. revert Hinp.
    induction Hc; intros Hinp; simpl; solve_related.
    (* what is left: the worlds of the induction hypotheses only grow *)
    all: grow.
  Qed.

  #[export] Instance related_failWstore {A1 A2 : Set} (RA : Rel World A1 A2) (w : World) :
    Related (RelWstore RA) w (@vcg.failWstore V1 A1) (@vcg.failWstore V2 A2).
  Proof. unfold vcg.failWstore. solve_related. Qed.

  (* related program contracts give related contracts for a call *)
  #[export] Instance related_lookup_contract (name : string) (w : World) :
    Related (RelProgContract acc RV ↣ RelOption (RelContract acc RV)) w
      (@vcg.lookup_contract V1 name) (@vcg.lookup_contract V2 name).
  Proof.
    intros cs1 cs2 Hcs.
    induction Hcs as [| c1 c2 rest1 rest2 [func d1 d2 Hd] Hrest IH]; simpl; [constructor |].
    destruct (decide (PL.funcName func = name)); [constructor; exact Hd | exact IH].
  Qed.

  #[export] Instance related_exec_stm (stm : PL.Stm) :
    forall w, Related (RelProgContract acc RV ↣ RelWstore RV) w (vcg.exec_stm LV1 stm) (vcg.exec_stm LV2 stm).
  Proof using HLV Hpreorder Hweaken. induction stm; intros w; simpl; solve_related. Qed.

  #[export] Instance related_wp (stm : PL.Stm) (w : World) :
    Related (RelProgContract acc RV ↣ □ (RelPost RV) ↣ RelStore RV ↣ RelProp acc RV) w
      (vcg.wp LV1 stm) (vcg.wp LV2 stm).
  Proof using HLV Hpreorder Hweaken. unfold vcg.wp. solve_related. Qed.

  #[export] Instance related_ignore_map (w : World) :
    Related ((RV ↣ RelProp acc RV) ↣ RelPost RV) w (@vcg.ignore_map V1) (@vcg.ignore_map V2).
  Proof. intros post1 post2 Hpost r1 r2 Hr store1 store2 _. exact (Hpost r1 r2 Hr). Qed.

  (* contracts *)

  #[export] Instance related_foas_contract_to_phoas_contract (c : Foas.Contract) (w : World) :
    Related (RelContract acc RV) w
      (Phoas.foas_contract_to_phoas_contract LV1 c) (Phoas.foas_contract_to_phoas_contract LV2 c).
  Proof using HLV Hpreorder Hweaken. destruct c; simpl; solve_related. Qed.

  #[export] Instance related_foas_func_contract_to_phoas_contract (c : Foas.FuncContract) (w : World) :
    Related (RelFuncContract acc RV) w
      (Phoas.foas_func_contract_to_phoas_contract LV1 c) (Phoas.foas_func_contract_to_phoas_contract LV2 c).
  Proof using HLV Hpreorder Hweaken. destruct c; simpl; solve_related. Qed.

  #[export] Instance related_foas_prog_contract_to_phoas_contract (cs : Foas.ProgContract) (w : World) :
    Related (RelProgContract acc RV) w
      (Phoas.foas_prog_contract_to_phoas_contract LV1 cs) (Phoas.foas_prog_contract_to_phoas_contract LV2 cs).
  Proof using HLV Hpreorder Hweaken.
    unfold Phoas.foas_prog_contract_to_phoas_contract.
    induction cs; simpl; solve_related.
  Qed.

  (* whole: the contract of the whole program, which specifies the calls *)
  #[export] Instance related_vc_body (w : World) :
    Related (RelProgContract acc RV ↣ RelEq ↣ RelContract acc RV ↣ RelProp acc RV) w
      (@vcg.vc_body V1 LV1) (@vcg.vc_body V2 LV2).
  Proof using HLV Hpreorder Hweaken.
    intros whole1 whole2 Hwhole func1 func2 Hfunc c1 c2 Hc.
    unfold RelEq in Hfunc. subst func2. destruct func1 as [functionName param body].
    revert Hwhole.
    induction Hc; intros Hwhole; simpl; solve_related.
    (* what is left: the worlds of the induction hypotheses only grow *)
    all: grow.
  Qed.

  #[export] Instance related_vc_func (w : World) :
    Related (RelProgContract acc RV ↣ RelFuncContract acc RV ↣ RelProp acc RV) w
      (@vcg.vc_func V1 LV1) (@vcg.vc_func V2 LV2).
  Proof using HLV Hpreorder Hweaken.
    intros whole1 whole2 Hwhole c1 c2 [func d1 d2 Hd]. simpl. solve_related.
  Qed.

  #[export] Instance related_vc_list (w : World) :
    Related (RelProgContract acc RV ↣ RelProgContract acc RV ↣ RelProp acc RV) w
      (@vcg.vc_list V1 LV1) (@vcg.vc_list V2 LV2).
  Proof using HLV Hpreorder Hweaken.
    intros whole1 whole2 Hwhole cs1 cs2 Hcs.
    induction Hcs; simpl; solve_related.
  Qed.

  #[export] Instance related_vc (w : World) :
    Related (RelProgContract acc RV ↣ RelProp acc RV) w (@vcg.vc V1 LV1) (@vcg.vc V2 LV2).
  Proof using HLV Hpreorder Hweaken. unfold vcg.vc. solve_related. Qed.

  (* the verification condition of a FOAS program contract *)
  Lemma rel_vc (cs : Foas.ProgContract) (w : World) :
    RelProp acc RV w
      (vcg.vc LV1 (Phoas.foas_prog_contract_to_phoas_contract LV1 cs))
      (vcg.vc LV2 (Phoas.foas_prog_contract_to_phoas_contract LV2 cs)).
  Proof using HLV Hpreorder Hweaken LV1 LV2 V1 V2 World acc RV. solve_related. Qed.

End Vcg.

#[export] Typeclasses Opaque RelStore RelPost RelWstore.



(* ------------------------------------------------------------------ *)
(* 4.5 Translation to HOAS and FOAS                                    *)
(* ------------------------------------------------------------------ *)

Lemma rel_phoas_to_hoas_foas (Γ : stringmap PL.Value)
  (p1 : Phoas.prop PL.Value) (p2 : Phoas.prop (Phoas.R PL.Arith))
  (Hp : RelProp subseteq RelReader Γ p1 p2) :
  RelHoasFoas Γ (Hoas.phoas_to_hoas p1) (Phoas.phoas_to_foas (dom Γ) p2).
Proof.
  induction Hp; cbn.
  - constructor.
  - constructor.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - (* Forall: FOAS binds a fresh name x, HOAS gets an arbitrary value v *)
    constructor.
    intro v.
    set (x := fresh_string_of_set "x" (dom w)).
    unfold "∘".
    assert (Hdom : dom w ∪ {[x]} = dom (<[x:=v]> w)).
    { rewrite dom_insert_L. set_solver. }
    rewrite Hdom.
    apply H0.
    + (* the extended store is an extension, because x is fresh *)
      apply insert_subseteq.
      apply not_elem_of_dom.
      apply fresh_string_of_set_fresh.
    + (* v is related to the reader that always returns Var x *)
      intros Γ' Hsub.
      constructor.
      eapply lookup_weaken; [apply lookup_insert_eq | exact Hsub].
  - (* Exists: same reasoning as Forall *)
    constructor.
    intro v.
    set (x := fresh_string_of_set "x" (dom w)).
    unfold "∘".
    assert (Hdom : dom w ∪ {[x]} = dom (<[x:=v]> w)).
    { rewrite dom_insert_L. set_solver. }
    rewrite Hdom.
    apply H0.
    + (* the extended store is an extension, because x is fresh *)
      apply insert_subseteq.
      apply not_elem_of_dom.
      apply fresh_string_of_set_fresh.
    + (* v is related to the reader that always returns Var x *)
      intros Γ' Hsub.
      constructor.
      eapply lookup_weaken; [apply lookup_insert_eq | exact Hsub].
  - (* Cmp: run the readers in the scope of the current store *)
    constructor; [apply H | apply H0]; reflexivity.
Qed.



(* ------------------------------------------------------------------ *)
(* 4.6 The generated verification conditions are related              *)
(* ------------------------------------------------------------------ *)

Theorem rel_vc_hoas_foas (cs : Foas.ProgContract) : RelHoasFoas ∅ (vcg.vc_hoas cs) (vcg.vc_foas cs).
Proof.
  apply rel_phoas_to_hoas_foas.
  apply (rel_vc _ rel_lv_reader rel_weakening_reader).
Qed.
