Require Import Basics.Overture Basics.Tactics Basics.Equivalences
  Basics.PathGroupoids Basics.Nat.
Require Import Types.Sigma.
Require Import Diagrams.Sequence Diagrams.Cocone.
Require Import Colimits.Colimit Colimits.Sequential.
Require Import WildCat.Core.
Require Import Pointed.Core Pointed.Loops Pointed.pEquiv.

Local Open Scope pointed_scope.
Local Close Scope trunc_scope.
Local Open Scope nat_scope.

(** * Sequential colimits of pointed types *)

(** A pointed sequence consists of pointed types and pointed structure maps. *)
Record pSequence@{u |} := {
  pseq_type : nat -> pType@{u};
  pseq_map : forall n, pseq_type n ->* pseq_type n.+1
}.

Coercion pseq_type : pSequence >-> Funclass.

(** The underlying sequence of types.  Both the vertices and edges of [sequence_graph] live in [Set]. *)
Definition sequence_psequence (A : pSequence@{u}) : Sequence@{u Set Set}
  := Build_Sequence (fun n => A n) (fun n => pseq_map A n).

(** A pointed cocone is an ordinary cocone together with pointedness at its zeroth leg.  Pointedness of all later legs follows recursively, so no additional coherence data is required. *)
Record pSeqCocone@{u v |} (A : pSequence@{u}) (X : pType@{v}) := {
  pseq_cocone_cocone : Cocone (sequence_psequence A) X;
  pseq_cocone_point : pseq_cocone_cocone 0 (point (A 0)) = point X
}.

Arguments pseq_cocone_cocone {A X}.
Arguments pseq_cocone_point {A X}.
Coercion pseq_cocone_cocone : pSeqCocone >-> Cocone.

(** Every leg of a pointed sequential cocone is pointed. *)
Fixpoint pseq_cocone_leg_point {A : pSequence} {X : pType}
  (C : pSeqCocone A X) (n : nat)
  : C n (point (A n)) = point X.
Proof.
  destruct n as [|n].
  - exact (pseq_cocone_point C).
  - refine (ap (C n.+1) (point_eq (pseq_map A n))^
      @ legs_comm C n n.+1 idpath@{Set} (point (A n))
      @ _).
    napply pseq_cocone_leg_point.
Defined.

Definition pseq_cocone_leg {A : pSequence} {X : pType}
  (C : pSeqCocone A X) (n : nat)
  : A n ->* X.
Proof.
  snapply Build_pMap.
  - exact (C n).
  - napply pseq_cocone_leg_point.
Defined.

Local Definition pseq_cocone_comm_point
  {X : Type} {x y z w : X}
  (p : x = y) (q : x = z) (r : z = w)
  : q = (p @ ((p^ @ q) @ r)) @ r^.
Proof.
  destruct p, q, r.
  reflexivity.
Defined.

(** The cocone equations are pointed homotopies. *)
Definition pseq_cocone_comm {A : pSequence} {X : pType}
  (C : pSeqCocone A X) (n : nat)
  : pseq_cocone_leg C n.+1 o* pseq_map A n
    ==* pseq_cocone_leg C n.
Proof.
  snapply Build_pHomotopy.
  - exact (legs_comm C n n.+1 idpath@{Set}).
  - cbn.
    unfold pseq_cocone_leg_point; cbn.
    rewrite ap_V.
    apply pseq_cocone_comm_point.
Defined.

(** Pointed maps and pointed commuting homotopies determine a pointed cocone. *)
Definition pseq_cocone_of_pmaps {A : pSequence} {X : pType}
  (f : forall n, A n ->* X)
  (h : forall n, f n.+1 o* pseq_map A n ==* f n)
  : pSeqCocone A X.
Proof.
  snapply Build_pSeqCocone.
  - snapply Build_Cocone.
    + exact (fun n => f n).
    + intros n m p.
      destruct p.
      exact (h n).
  - exact (point_eq (f 0)).
Defined.

(** The sequential colimit is pointed by the image of the zeroth basepoint. *)
Definition pSeqColimit@{u |} (A : pSequence@{u}) : pType@{u}
  := [Colimit@{u u u u u Set Set} (sequence_psequence A),
      @colim sequence_graph (sequence_psequence A) 0
        (point (A 0))].

(** The canonical pointed cocone into the sequential colimit. *)
Definition pseq_cocone_colimit (A : pSequence)
  : pSeqCocone A (pSeqColimit A).
Proof.
  snapply Build_pSeqCocone.
  - exact (cocone_colimit (sequence_psequence A)).
  - reflexivity.
Defined.

Definition pseq_inj (A : pSequence) (n : nat)
  : A n ->* pSeqColimit A
  := pseq_cocone_leg (pseq_cocone_colimit A) n.

Definition pseq_glue (A : pSequence) (n : nat)
  : pseq_inj A n.+1 o* pseq_map A n
    ==* pseq_inj A n
  := pseq_cocone_comm (pseq_cocone_colimit A) n.

(** The pointed recursor for a sequential colimit. *)
Definition pseq_colimit_rec@{u v |} {A : pSequence@{u}} {X : pType@{v}}
  (C : pSeqCocone A X)
  : pSeqColimit A ->* X.
Proof.
  snapply Build_pMap.
  - exact (Colimit_rec X C).
  - exact (pseq_cocone_point C).
Defined.

(** The pointed recursor is an equivalence.  The source and target universes [u] and [v] are independent; [w] bounds both for the types of cocones and maps. *)
Definition equiv_pseq_colimit_rec@{u v w | u <= w, v <= w} `{Funext}
  (A : pSequence@{u}) (X : pType@{v})
  : pSeqCocone A X <~> (pSeqColimit A ->* X).
Proof.
  refine (issig_pmap _ _ oE _).
  refine (equiv_functor_sigma_pb
    (equiv_colimit_rec@{v w w u u u u Set Set w w w w}
      (D := sequence_psequence A) X) oE _).
  apply equiv_inverse; issig.
Defined.

(** ** Shifting and looping pointed sequences *)

Definition pseq_succ (A : pSequence) : pSequence
  := Build_pSequence (fun n => A n.+1) (fun n => pseq_map A n.+1).

(** Dropping the zeroth term does not change a pointed sequential colimit. *)
Definition pequiv_pseq_colimit_succ@{u |} (A : pSequence@{u})
  : pSeqColimit (pseq_succ A) <~>* pSeqColimit A.
Proof.
  snapply Build_pEquiv'.
  - exact (equiv_colim_succ_seq_to_colim_seq
      (sequence_psequence A)).
  - exact (point_eq (pseq_inj A 1)).
Defined.

(** The functor [loops] acts on [pType@{u}], which lives in a larger universe [v]. *)
Definition pseq_loops@{u v | u < v} (A : pSequence@{u}) : pSequence@{u}
  := Build_pSequence (fun n => loops (A n))
      (fun n => fmap@{v v u u} loops (pseq_map A n)).

(** Applying loops to the canonical legs gives a cocone over the levelwise loop sequence. *)
Definition pseq_cocone_loops (A : pSequence@{u})
  : pSeqCocone (pseq_loops@{u v} A) (loops (pSeqColimit A)).
Proof.
  snapply pseq_cocone_of_pmaps.
  - exact (fun n => fmap loops (pseq_inj A n)).
  - intro n.
    refine ((fmap_comp loops
      (pseq_map A n) (pseq_inj A n.+1))^* @* _).
    exact (fmap2 loops (pseq_glue A n)).
Defined.

(** The canonical comparison from the colimit of the loop spaces to the loop space of the colimit. *)
Definition pseq_colimit_loops@{u v | u < v} (A : pSequence@{u})
  : pSeqColimit (pseq_loops@{u v} A) ->* loops (pSeqColimit A)
  := pseq_colimit_rec (pseq_cocone_loops A).
