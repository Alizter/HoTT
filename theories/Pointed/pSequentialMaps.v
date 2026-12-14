Require Import Basics.Overture Basics.Tactics Basics.Equivalences
  Basics.PathGroupoids Basics.Nat.
Require Import Types.Paths.
Require Import Colimits.Colimit Colimits.Sequential.
Require Import WildCat.Core WildCat.Square.
Require Import Pointed.Core Pointed.Loops Pointed.pSequential.

Local Set Universe Minimization ToSet.
Local Open Scope nat_scope.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

(** * Maps of pointed sequential colimits *)

(** When a cocone is given by pointed maps, the computation rule on each injection holds as a pointed homotopy.  The functions agree by computation, but the basepoint paths need not agree definitionally beyond the zeroth stage. *)
Section Computation.
  Context {A : pSequence} {X : pType}
    (f : forall n, A n ->* X) (h : forall n, f n.+1 o* pseq_map A n ==* f n).

  Let F := pseq_colimit_rec (pseq_cocone_of_pmaps f h).

  Local Definition leg_point (n : nat)
    : point_eq (F o* pseq_inj A n) = point_eq (f n).
  Proof.
    induction n as [|n ih].
    - apply concat_1p.
    - change (ap F (ap (pseq_inj A n.+1) (point_eq (pseq_map A n))^
        @ pseq_glue A n (point (A n)) @ point_eq (pseq_inj A n)) @ point_eq F
          = point_eq (f n.+1)).
      rewrite !ap_pp.
      assert (ap F (pseq_glue A n (point (A n))) = h n (point (A n))) as beta.
      { exact (Colimit_rec_beta_colimp X (pseq_cocone_of_pmaps f h) n n.+1 1 _). }
      rewrite beta.
      rewrite (concat_pp_p _ (ap F (point_eq (pseq_inj A n))) _).
      change (ap F (point_eq (pseq_inj A n)) @ point_eq F)
        with (point_eq (F o* pseq_inj A n)).
      rewrite ih, <- ap_compose, ap_V, concat_pp_p.
      apply moveR_Vp.
      exact (moveR_pM _ _ _ (dpoint_eq (h n))).
  Defined.

  Definition pseq_colimit_rec_inj (n : nat) : F o* pseq_inj A n ==* f n.
  Proof.
    snapply Build_pHomotopy.
    1: reflexivity.
    exact ((leg_point n @@ 1) @ concat_pV _)^.
  Defined.
End Computation.

(** A map of pointed sequences includes a pointed homotopy for every transition square. *)
Record pSequenceMap@{i j |} (A : pSequence@{i}) (B : pSequence@{j}) := {
  pseq_map_level : forall n, A n ->* B n;
  pseq_map_comm : forall n, pseq_map B n o* pseq_map_level n
    ==* pseq_map_level n.+1 o* pseq_map A n
}.
Arguments Build_pSequenceMap {A B} _ _.
Arguments pseq_map_comm {A B} _ _.
Coercion pseq_map_level : pSequenceMap >-> Funclass.

Definition pseq_succ_map {A B : pSequence} (f : pSequenceMap A B)
  : pSequenceMap (pseq_succ A) (pseq_succ B)
  := @Build_pSequenceMap (pseq_succ A) (pseq_succ B)
       (fun n => f n.+1) (fun n => pseq_map_comm f n.+1).

Definition pseq_loops_map@{i j u v | i <= u, j <= u, u < v}
  {A : pSequence@{i}} {B : pSequence@{j}} (f : pSequenceMap A B)
  : pSequenceMap (pseq_loops@{i v} A) (pseq_loops@{j v} B).
Proof.
  snapply Build_pSequenceMap.
  - exact (fun n => fmap@{v v u u} loops (f n)).
  - intro n. exact (fmap_square@{v Set Set u u v u u} loops (pseq_map_comm f n)).
Defined.

(** Precompose the canonical cocone with a map of sequences. *)
Definition pseq_map_cocone_comm {A B : pSequence} (f : pSequenceMap A B) (n : nat)
  : (pseq_inj B n.+1 o* f n.+1) o* pseq_map A n ==* pseq_inj B n o* f n
  := pmap_compose_assoc _ _ _
       @* pmap_postwhisker (pseq_inj B n.+1) (pseq_map_comm f n)^*
       @* (pmap_compose_assoc _ _ _)^*
       @* pmap_prewhisker (f n) (pseq_glue B n).

Definition functor_pseq_colimit@{i j |} {A : pSequence@{i}} {B : pSequence@{j}}
  (f : pSequenceMap A B) : pSeqColimit A ->* pSeqColimit B
  := pseq_colimit_rec (pseq_cocone_of_pmaps (A:=A)
       (fun n => pseq_inj B n o* f n) (pseq_map_cocone_comm f)).

(** On gluing paths we first traverse the transition square backwards, then glue in the target sequence. *)
Definition functor_pseq_colimit_glue@{i j |} {A : pSequence@{i}} {B : pSequence@{j}}
  (f : pSequenceMap A B)
  (n : nat) (x : A n)
  : ap (functor_pseq_colimit f) (pseq_glue A n x)
    = ap (pseq_inj B n.+1) (pseq_map_comm f n x)^ @ pseq_glue B n (f n x).
Proof.
  refine (Colimit_rec_beta_colimp@{j i i i i Set Set} (pSeqColimit B)
    (pseq_cocone_of_pmaps (A:=A)
    (fun n => pseq_inj B n o* f n) (pseq_map_cocone_comm f)) n n.+1 1 x @ _).
  apply whiskerR. exact (concat_p1 _ @ concat_1p _).
Defined.

(** ** Identity and composition *)

Definition pseq_idmap (A : pSequence) : pSequenceMap A A.
Proof.
  snapply Build_pSequenceMap.
  - exact (fun _ => pmap_idmap).
  - intro n. exact (pmap_precompose_idmap _ @* (pmap_postcompose_idmap _)^*).
Defined.

Definition functor_pseq_colimit_idmap@{u |} (A : pSequence@{u})
  : functor_pseq_colimit (pseq_idmap A) ==* pmap_idmap.
Proof.
  snapply Build_pHomotopy.
  - snapply seq_colimit_uniq.
    + intros n x. reflexivity.
    + intros n x. apply equiv_p1_1q.
      refine (functor_pseq_colimit_glue (pseq_idmap A) n x @ _).
      exact (concat_1p _ @ (ap_idmap _)^).
  - reflexivity.
Defined.

Definition pseq_compose@{i j k u v | i <= u, j <= u, k <= u, u < v}
  {A : pSequence@{i}} {B : pSequence@{j}} {C : pSequence@{k}}
  (g : pSequenceMap B C) (f : pSequenceMap A B) : pSequenceMap A C.
Proof.
  snapply Build_pSequenceMap.
  - exact (fun n => g n o* f n).
  - exact (fun n => hconcat@{v u u} (A:=pType@{u}) (pseq_map_comm f n) (pseq_map_comm g n)).
Defined.

Local Definition pseq_compose_comm@{i j k u v | i <= u, j <= u, k <= u, u < v}
  {A : pSequence@{i}} {B : pSequence@{j}} {C : pSequence@{k}}
  (g : pSequenceMap B C) (f : pSequenceMap A B) (n : nat) (x : A n)
  : pseq_map_comm (pseq_compose@{i j k u v} g f) n x
    = pseq_map_comm g n (f n x) @ ap (g n.+1) (pseq_map_comm f n x).
Proof.
  refine (concat_p1 _ @ _).
  apply whiskerR. exact (concat_p1 _ @ concat_1p _).
Defined.

Definition functor_pseq_colimit_compose@{i j k u v | i <= u, j <= u, k <= u, u < v}
  {A : pSequence@{i}} {B : pSequence@{j}} {C : pSequence@{k}}
  (g : pSequenceMap B C) (f : pSequenceMap A B)
  : functor_pseq_colimit (pseq_compose@{i j k u v} g f)
    ==* functor_pseq_colimit g o* functor_pseq_colimit f.
Proof.
  snapply Build_pHomotopy.
  - snapply seq_colimit_uniq.
    + intros n x. reflexivity.
    + intros n x. apply equiv_p1_1q.
      lhs napply (functor_pseq_colimit_glue (pseq_compose@{i j k u v} g f) n x).
      rhs napply (ap_compose (functor_pseq_colimit f) (functor_pseq_colimit g)
        (pseq_glue A n x)).
      rhs napply (ap _ (functor_pseq_colimit_glue f n x)).
      rhs napply ap_pp.
      rewrite pseq_compose_comm@{i j k u v}, inv_pp, (inverse_ap (g n.+1) (pseq_map_comm f n x)).
      rewrite ap_pp, concat_pp_p.
      apply concat2.
      * exact ((ap_compose (g n.+1) (pseq_inj C n.+1) _)^
          @ ap_compose (pseq_inj B n.+1) (functor_pseq_colimit g) _).
      * exact (functor_pseq_colimit_glue g n (f n x))^.
  - symmetry. apply moveR_pV. rewrite concat_1p.
    cbn. rewrite !concat_p1, ap_pp.
    apply whiskerR.
    exact ((ap_compose (g 0) (pseq_inj C 0) _)^
      @ ap_compose (pseq_inj B 0) (functor_pseq_colimit g) _).
Defined.

(** The equivalence that drops the zeroth stage is natural in the sequence. *)
Definition functor_pseq_colimit_succ@{i j |} {A : pSequence@{i}} {B : pSequence@{j}}
  (f : pSequenceMap A B)
  : functor_pseq_colimit f o* pequiv_pseq_colimit_succ A
    ==* pequiv_pseq_colimit_succ B o* functor_pseq_colimit (pseq_succ_map f).
Proof.
  snapply Build_pHomotopy.
  - snapply seq_colimit_uniq.
    + intros n x. reflexivity.
    + intros n x. apply equiv_p1_1q.
      refine (ap_compose (pequiv_pseq_colimit_succ A) (functor_pseq_colimit f)
        (pseq_glue (pseq_succ A) n x) @ _).
      refine (ap (ap (functor_pseq_colimit f))
        (colim_succ_seq_to_colim_seq_beta_glue (sequence_psequence A) n x) @ _).
      refine (functor_pseq_colimit_glue f n.+1 x @ _).
      rhs napply (ap_compose (functor_pseq_colimit (pseq_succ_map f))
        (pequiv_pseq_colimit_succ B) (pseq_glue (pseq_succ A) n x)).
      rhs napply (ap _ (functor_pseq_colimit_glue (pseq_succ_map f) n x)).
      rhs napply ap_pp.
      exact (ap_compose (pseq_inj (pseq_succ B) n.+1) (pequiv_pseq_colimit_succ B) _
        @@ (colim_succ_seq_to_colim_seq_beta_glue (sequence_psequence B) n (f n.+1 x))^).
  - refine (_ @ (1 @@ _)).
    1: exact (dpoint_eq (pseq_colimit_rec_inj (A:=A)
      (fun n => pseq_inj B n o* f n) (pseq_map_cocone_comm f) 1)).
    apply ap, whiskerR. cbn. rewrite concat_p1.
    exact (ap_compose (pseq_inj (pseq_succ B) 0) (pequiv_pseq_colimit_succ B)
      (point_eq (f 1%nat))).
Defined.
