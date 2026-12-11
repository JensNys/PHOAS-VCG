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

From Phoas Require Import programmingLanguage foas phoas hoas.

Module vcg.
Definition Wstore (V A:Set) := (A -> stringmap V -> Phoas.prop V) -> stringmap V -> Phoas.prop V.



  (* run a computation with a postcondition from a store *)
  Definition run (V A:Set) (c : Wstore V A) (post : A -> stringmap V -> Phoas.prop V) (store : stringmap V) : Phoas.prop V :=
  c post store.

  Definition ret (V A:Set) (a:A) : Wstore V A := fun post store => post a store.
  Definition bind (V A B:Set) (c : Wstore V A) (k : A->Wstore V B) : Wstore V B :=
  fun post store1 => c (fun a store2 => (k a) post store2) store1.

  Definition lookupWstore (V : Set)  (varname : string) : Wstore V V :=
  fun post store => match (lookup varname store) with 
                        | None => Phoas.F V
                        | Some value => post value store
                    end.

  Definition lookupWstore_safe (V : Set)  (varname : string) : Wstore V (option V) :=
  fun post store => post (lookup varname store) store.

  Definition insertWstore (V : Set)  (varname : string) (v:V) : Wstore V unit  :=
  fun post store => post tt (insert varname v store).

  Definition deleteWstore (V : Set)  (varname : string) : Wstore V unit  :=
  fun post store => post tt (delete varname store).

  Definition restoreWstore (V : Set)  (varname : string) (oldvalue : option V) : Wstore V unit  :=
  match oldvalue with
  | None => deleteWstore varname
  | Some v => insertWstore varname v
  end.

  Fixpoint exec_arith (V:Set) (VA : Phoas.LogicalValue V) (a : PL.Arith) : (Wstore V V):= 
  match a with
  | PL.Lit n => ret (VA.(Phoas.lit) n)
  | PL.Var x => lookupWstore x
  | PL.Add a1 a2 => bind (exec_arith VA a1)  (fun x =>
                    bind (exec_arith VA a2)  (fun y =>
                    ret (VA.(Phoas.add) x y)))
  | PL.Sub a1 a2 => bind (exec_arith VA a1)  (fun x =>
                    bind (exec_arith VA a2)  (fun y =>
                    ret (VA.(Phoas.sub) x y)))
  | PL.Mul a1 a2 => bind (exec_arith VA a1)  (fun x =>
                    bind (exec_arith VA a2)  (fun y =>
                    ret (VA.(Phoas.mul) x y)))
  end.

  (* the proposition p has to hold, and so does the rest of the computation *)
  Definition assertWstore (V : Set) (p : Phoas.prop V) : Wstore V unit :=
  fun post store => Phoas.And p (post tt store).

  (* continue only under the assumption p *)
  Definition assumeWstore (V : Set) (p : Phoas.prop V) : Wstore V unit :=
  fun post store => Phoas.Implies p (post tt store).

  (* angelic choice of a value: the postcondition has to hold for some value *)
  Definition angelic (V : Set) : Wstore V V :=
  fun post store => Phoas.Exists (fun v => post v store).

  (* demonic choice of a value: the postcondition has to hold for all values *)
  Definition demonic (V : Set) : Wstore V V :=
  fun post store => Phoas.Forall (fun v => post v store).

  (* both computations have to satisfy the postcondition *)
  Definition demonicWstore (V A : Set) (m1 m2 : Wstore V A) : Wstore V A :=
  fun post store => Phoas.And (m1 post store) (m2 post store).

  (* the computation fails: nothing can be proven after it *)
  Definition failWstore (V A : Set) : Wstore V A :=
  fun post store => Phoas.F V.

  (* A call with input inp, specified by the contract of the function: the
     logic variables of the contract are chosen angelically, the input has to
     be the argument of the contract and the precondition has to hold. The
     result is chosen demonically, and the postcondition may be assumed for it. *)
  Fixpoint exec_call (V : Set) (inp : V) (contract : Phoas.Contract V) : Wstore V V :=
  match contract with
  | Phoas.ForallC f => bind (@angelic V) (fun v => exec_call inp (f v))
  | Phoas.HoareTriple pre arg post =>
      bind (assertWstore (Phoas.Cmp Equal arg inp)) (fun _ =>
      bind (assertWstore pre)                       (fun _ =>
      bind (@demonic V)                             (fun result =>
      bind (assumeWstore (post result))             (fun _ =>
      ret result))))
  end.

  (* the contract of the function with the given name: the first one in the
     list, like PL.lookupFunc *)
  Fixpoint lookup_contract (V : Set) (name : string) (contracts : Phoas.ProgContract V)
    : option (Phoas.Contract V) :=
  match contracts with
  | nil => None
  | cons (Phoas.MkFuncContract func c) rest =>
      if decide (PL.funcName func = name) then Some c else lookup_contract name rest
  end.

  (* contracts: the contracts of all functions of the program, used for calls.
     A call of a function without a contract fails. *)
  Fixpoint exec_stm (V:Set) (VA : Phoas.LogicalValue V) (stm : PL.Stm) (contracts : Phoas.ProgContract V) : (Wstore V V):=
  match stm with
  | PL.Expr a => exec_arith VA a
  | PL.Let var a body => bind (exec_stm VA a contracts)          (fun  x =>
                         bind (lookupWstore_safe var)            (fun  previous =>
                         bind (insertWstore var x)               (fun _ =>
                         bind (exec_stm VA body contracts)       (fun result =>
                         bind (restoreWstore var previous)       (fun _ =>
                         ret result)))))
  | PL.If r a1 a2 s1 s2 => bind (exec_arith VA a1) (fun v1 =>
                           bind (exec_arith VA a2) (fun v2 =>
                           demonicWstore
                             (bind (assumeWstore (Phoas.Cmp r v1 v2)) (fun _ =>
                              exec_stm VA s1 contracts))
                             (bind (assumeWstore (Phoas.Implies (Phoas.Cmp r v1 v2) (Phoas.F V))) (fun _ =>
                              exec_stm VA s2 contracts))))
  | PL.Call name a => bind (exec_arith VA a) (fun inp =>
                      match lookup_contract name contracts with
                      | Some c => exec_call inp c
                      | None => @failWstore V V
                      end)
  end.

  Definition wp (V:Set) (VA : Phoas.LogicalValue V) (stm : PL.Stm) (contracts : Phoas.ProgContract V)
    (post : V -> stringmap V -> Phoas.prop V)  (initStore : stringmap V) : Phoas.prop V :=
  run (exec_stm VA stm contracts) post initStore.

  Definition ignore_map (V:Set) (post : V->Phoas.prop V) : V->stringmap V->Phoas.prop V :=
  fun result _ => post result.

  (* the verification condition of the contract c of function func, over any
     type of logic variables. whole is the contract of the whole program:
     calls are specified by it. *)
  Fixpoint vc_body (V:Set) (VA : Phoas.LogicalValue V) (whole : Phoas.ProgContract V)
    (func : PL.Func) (contract : Phoas.Contract V) : Phoas.prop V :=
  match contract with
  | Phoas.ForallC f => Phoas.Forall (fun v => vc_body VA whole func (f v))
  | Phoas.HoareTriple pre arg post =>
      match func with
      | PL.Fun functionName param body =>
          Phoas.Implies pre (wp VA body whole (ignore_map post) {[ param := arg ]})
      end
  end.

  Definition vc_func (V:Set) (VA : Phoas.LogicalValue V) (whole : Phoas.ProgContract V)
    (c : Phoas.FuncContract V) : Phoas.prop V :=
  match c with Phoas.MkFuncContract func contract => vc_body VA whole func contract end.

  (* the verification conditions of the function contracts cs *)
  Fixpoint vc_list (V:Set) (VA : Phoas.LogicalValue V) (whole cs : Phoas.ProgContract V) : Phoas.prop V :=
  match cs with
  | nil => Phoas.T V
  | cons c rest => Phoas.And (vc_func VA whole c) (vc_list VA whole rest)
  end.

  (* the verification condition of a program contract: that of each function *)
  Definition vc (V:Set) (VA : Phoas.LogicalValue V) (contracts : Phoas.ProgContract V) : Phoas.prop V :=
  vc_list VA contracts contracts.

  (* the verification condition of a FOAS program contract: translate the
     contract to PHOAS, generate the verification condition and translate it back *)
  Definition vc_hoas (cs : Foas.ProgContract) : Hoas.prop :=
  Hoas.phoas_to_hoas (vc Phoas.valueLogicalValue (Phoas.foas_prog_contract_to_phoas_contract Phoas.valueLogicalValue cs)).

  Definition vc_foas (cs : Foas.ProgContract) : Foas.prop :=
  Phoas.phoas_to_foas ∅ (vc Phoas.R_logicVariable (Phoas.foas_prog_contract_to_phoas_contract Phoas.R_logicVariable cs)).

  (* the verification condition of a HOAS program contract, as for vc *)
  Fixpoint vc_just_hoas_body (whole : Hoas.ProgContract) (func : PL.Func) (c : Hoas.Contract) : Hoas.prop :=
  match c with
  | Hoas.ForallC f => Hoas.Forall (fun v => vc_just_hoas_body whole func (f v))
  | Hoas.HoareTriple pre arg post =>
      match func with
      | PL.Fun functionName param body =>
          Hoas.Implies pre
            (Hoas.phoas_to_hoas (wp Phoas.valueLogicalValue body (Hoas.hoas_to_phoas_prog_contract whole)
               (ignore_map (Hoas.hoas_to_phoas ∘ post)) {[ param := arg ]}))
      end
  end.

  Definition vc_just_hoas_func (whole : Hoas.ProgContract) (c : Hoas.FuncContract) : Hoas.prop :=
  match c with Hoas.MkFuncContract func contract => vc_just_hoas_body whole func contract end.

  Fixpoint vc_just_hoas_list (whole cs : Hoas.ProgContract) : Hoas.prop :=
  match cs with
  | nil => Hoas.T
  | cons c rest => Hoas.And (vc_just_hoas_func whole c) (vc_just_hoas_list whole rest)
  end.

  Definition vc_just_hoas (cs : Hoas.ProgContract) : Hoas.prop :=
  vc_just_hoas_list cs cs.

  Lemma vc_body_phoas_to_hoas (whole : Phoas.ProgContract PL.Value) (func : PL.Func) (c : Phoas.Contract PL.Value) :
    Hoas.phoas_to_hoas (vc_body Phoas.valueLogicalValue whole func c)
    = vc_just_hoas_body (Hoas.phoas_to_hoas_prog_contract whole) func (Hoas.phoas_to_hoas_contract c).
  Proof.
  induction c as [f IH | pre arg post]; simpl.
  - f_equal. extensionality v. apply IH.
  - destruct func as [functionName param body]. simpl.
    (* the contracts and the postcondition go to HOAS and back *)
    rewrite Hoas.inverse_prog_contract.
    repeat f_equal. extensionality r. unfold "∘".
    symmetry. apply Hoas.inverse_formula.
  Qed.

  Lemma vc_list_phoas_to_hoas (whole cs : Phoas.ProgContract PL.Value) :
    Hoas.phoas_to_hoas (vc_list Phoas.valueLogicalValue whole cs)
    = vc_just_hoas_list (Hoas.phoas_to_hoas_prog_contract whole) (Hoas.phoas_to_hoas_prog_contract cs).
  Proof.
  induction cs as [| [func c] rest IH]; simpl.
  - reflexivity.
  - rewrite IH, vc_body_phoas_to_hoas. reflexivity.
  Qed.

  (* generating the verification condition commutes with the translation to HOAS *)
  Lemma vc_phoas_to_hoas (cs : Phoas.ProgContract PL.Value) :
    Hoas.phoas_to_hoas (vc Phoas.valueLogicalValue cs) = vc_just_hoas (Hoas.phoas_to_hoas_prog_contract cs).
  Proof.
  apply vc_list_phoas_to_hoas.
  Qed.

  Lemma vc_hoas_unfold: forall (cs : Foas.ProgContract),
    vc_hoas cs = vc_just_hoas (Hoas.foas_prog_contract_to_hoas_contract cs).
  Proof.
  intros cs. unfold vc_hoas. rewrite vc_phoas_to_hoas.
  unfold Hoas.phoas_to_hoas_prog_contract, Phoas.foas_prog_contract_to_phoas_contract,
    Hoas.foas_prog_contract_to_hoas_contract.
  rewrite map_map. reflexivity.
  Qed.

End vcg.
