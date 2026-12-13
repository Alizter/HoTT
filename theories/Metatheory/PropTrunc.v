From HoTT Require Import Basics Types.
Require Import Diagrams.Cocone Diagrams.Diagram Diagrams.Sequence.
Require Import Homotopy.Join.Core.
Require Import Colimits.Colimit Colimits.Sequential.

Local Open Scope nat_scope.
Local Open Scope path_scope.

(** * Propositional truncation as a colimit. *)

(** In this file we give an alternative construction of the propositional truncation using colimits. This can serve as a metatheoretic justification that propositional truncations exist. *)

(** The sequence of increasing joins. *)
Definition Join_seq (A : Type) : Sequence.
Proof.
  srapply Build_Sequence.
  1: exact (iterated_join A).
  intros n.
  exact joinr.
Defined.

(** Propositional truncation can be defined as the colimit of this sequence. *)
Definition PropTrunc A : Type := Colimit (Join_seq A).

(** The constructor is given by the colimit constructor. *)
Definition ptr_in {A} : A -> PropTrunc A := colim (D:=Join_seq A) 0.

(** The sequential colimit of this sequence is the propositional truncation. *)

(** Universal property of propositional truncation. *)
Lemma equiv_PropTrunc_rec `{Funext} (A P : Type) `{IsHProp P}
  : (PropTrunc A -> P) <~> (A -> P).
Proof.
  refine (_ oE equiv_colim_seq_rec _ P).
  srapply equiv_iff_hprop.
  { intros h.
    exact (h 0). }
  intros f.
  induction n.
  - exact f.
  - cbn.
    srapply Join_rec.
    1,2: assumption.
    intros a b.
    rapply path_ishprop.
Defined.

(** Recursion into a proposition only needs maps, not function extensionality. *)
Definition proptrunc_rec {A P : Type} `{IsHProp P} (f : A -> P)
  : PropTrunc A -> P.
Proof.
  snapply Colimit_rec.
  snapply Build_Cocone.
  2: intros n m p x; apply path_ishprop.
  intro n; induction n as [|n IH].
  - exact f.
  - refine (Join_rec f IH _).
    intros a x; apply path_ishprop.
Defined.

Section JoinTelescope.
Context (A : Type).
Local Abbreviation T := (PropTrunc A).
Local Abbreviation J := (Join_seq A).

(** A generator makes the telescope contractible, pointwise. *)
Local Definition gen_contr (a : A) : Contr T.
Proof.
  refine (contr_colim_seq_into_prop J
    (fun n => match n as k return J k with
             | O => a
             | S m => @joinl A (iterated_join A m) a
             end) _).
  intros n x.
  exact (jglue a x).
Defined.

(** Eliminate only into paths to a fixed endpoint; in particular, never
    eliminate into a type of contraction functions. *)
Local Fixpoint stage_path (y : T) (n : nat) : forall x : J n, inj J n x = y.
Proof.
  destruct n as [|n].
  - intro a.
    exact ((@contr T (gen_contr a) (ptr_in a))^ @
           @contr T (gen_contr a) y).
  - change (forall w : Join A (J n), inj J n.+1 w = y).
    refine (Join_ind (fun w => inj J n.+1 w = y)
      (fun a => (@contr T (gen_contr a) (inj J n.+1 (joinl a)))^
        @ @contr T (gen_contr a) y)
      (fun x => glue J n x @ stage_path y n x) _).
    intros a x.
    apply (@path_contr _ (@contr_paths_contr T (gen_contr a) _ _)).
Defined.

#[export] Instance ishprop_proptrunc : IsHProp T.
Proof.
  apply hprop_allpath.
  enough (p : forall y x : T, x = y) by exact (fun x y => p y x).
  intro y.
  refine (Colimit_ind (fun x => x = y) (stage_path y) _).
  intros n m [] x.
  rewrite transport_paths_Fl, ap_idmap.
  exact (concat_V_pp (glue J n x) (stage_path y n x)).
Defined.
End JoinTelescope.
