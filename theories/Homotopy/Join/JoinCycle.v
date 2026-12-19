From HoTT Require Import Basics.
From HoTT.Homotopy.Join Require Import Core TriJoin JoinAssoc.
From HoTT.WildCat Require Import Core Universe Yoneda.

(** * Cyclic permutation of the triple join *)

(** Precomposition acts in the opposite direction: data on [A, B, C] become data on [B, C, A]. The two edges incident to [A] reverse direction. *)
Definition trijoinrecdata_cycle {A B C P : Type}
  (f : TriJoinRecData A B C P) : TriJoinRecData B C A P.
Proof.
  snapply (Build_TriJoinRecData (j2 f) (j3 f) (j1 f)).
  - exact (j23 f).
  - intros b a; exact (j12 f a b)^.
  - intros c a; exact (j13 f a c)^.
  - intros b c a; cbn beta.
    apply moveR_pV, moveL_Vp.
    exact (j123 f a b c).
Defined.

Definition trijoin_cycle_recdata (A B C : Type)
  : TriJoinRecData A B C (TriJoin C A B)
  := trijoinrecdata_cycle (trijoinrecdata_trijoin C A B).

Definition trijoin_cycle (A B C : Type)
  : TriJoin A B C -> TriJoin C A B
  := trijoin_rec (trijoin_cycle_recdata A B C).

Instance is0functor_trijoinrecdata_cycle (A B C P : Type)
  : Is0Functor (@trijoinrecdata_cycle A B C P).
Proof.
  constructor; intros f g p.
  snapply Build_TriJoinRecPath.
  - exact (h2 p).
  - exact (h3 p).
  - exact (h1 p).
  - exact (h23 p).
  - intros b a; cbn beta zeta.
    prism_ind_two g p a b _X_; cbn beta.
    apply concat_p1_1p.
  - intros c a; cbn beta zeta.
    prism_ind_two g p a _X_ c; cbn beta.
    apply concat_p1_1p.
  - intros b c a; cbn beta zeta.
    prism_ind g p a b c; cbn beta.
    by triangle_ind f a b c.
Defined.

Definition trijoinrecdata_cycle_nat {A B C P Q : Type}
  (g : P -> Q) (f : TriJoinRecData A B C P)
  : trijoinrecdata_fun g (trijoinrecdata_cycle f)
    $== trijoinrecdata_cycle (trijoinrecdata_fun g f).
Proof.
  bundle_trijoinrecpath; intros; cbn.
  - reflexivity.
  - apply ap_V.
  - apply ap_V.
  - by triangle_ind f c a b.
Defined.

Definition trijoin_rec_trijoin_cycle {A B C P : Type}
  (f : TriJoinRecData C A B P)
  : trijoin_rec f o trijoin_cycle A B C
    == trijoin_rec (trijoinrecdata_cycle f).
Proof.
  intro x.
  refine ((trijoin_rec_nat A B C (trijoin_rec f)
    (trijoin_cycle_recdata A B C) x)^ @ _).
  refine (fmap (@trijoin_rec A B C P) _ x).
  transitivity (trijoinrecdata_cycle (trijoin_rec_inv (trijoin_rec f))).
  - exact (trijoinrecdata_cycle_nat (trijoin_rec f)
      (trijoinrecdata_trijoin C A B)).
  - exact (fmap (@trijoinrecdata_cycle C A B P) (trijoin_rec_beta f)).
Defined.

Definition trijoinrecdata_cycle_cycle_cycle {A B C P : Type}
  (f : TriJoinRecData A B C P)
  : trijoinrecdata_cycle (trijoinrecdata_cycle (trijoinrecdata_cycle f))
    $== f.
Proof.
  bundle_trijoinrecpath; intros; cbn.
  1-3: apply inv_V.
  by triangle_ind f a b c.
Defined.

Definition trijoin_cycle_cycle_cycle (A B C : Type)
  : trijoin_cycle A B C o trijoin_cycle B C A o trijoin_cycle C A B
    == idmap.
Proof.
  tapply (opyon_faithful_0gpd (A:=Type)).
  intros P f.
  pose (p := issect_trijoin_rec_inv f).
  intro x; refine ((p _)^ @ _ @ p _); clear p.
  generalize (trijoin_rec_inv f) as t; intro t; clear f.
  do 3 lhs napply trijoin_rec_trijoin_cycle.
  exact (fmap trijoin_rec (trijoinrecdata_cycle_cycle_cycle t) x).
Defined.

Instance isequiv_trijoin_cycle (A B C : Type)
  : IsEquiv (trijoin_cycle A B C).
Proof.
  snapply isequiv_adjointify.
  - exact (trijoin_cycle B C A o trijoin_cycle C A B).
  - exact (trijoin_cycle_cycle_cycle A B C).
  - exact (trijoin_cycle_cycle_cycle B C A).
Defined.

Definition trijoin_cycle_nat' {A B C A' B' C' : Type}
  (f : A -> A') (g : B -> B') (h : C -> C')
  : trijoin_cycle A' B' C' o functor_trijoin f g h
    == functor_trijoin h f g o trijoin_cycle A B C.
Proof.
  intro x.
  rhs napply trijoin_rec_trijoin_cycle.
  napply trijoin_rec_functor_trijoin.
Defined.

Definition trijoin_cycle_nat {A B C A' B' C' : Type}
  (f : A -> A') (g : B -> B') (h : C -> C')
  : trijoin_cycle A' B' C' o functor_join f (functor_join g h)
    == functor_join h (functor_join f g) o trijoin_cycle A B C.
Proof.
  intro x.
  lhs nrefine (ap _ (functor_trijoin_as_functor_join f g h x)).
  rhs napply functor_trijoin_as_functor_join.
  apply trijoin_cycle_nat'.
Defined.

(** The cycle used in the octagon agrees with the composite used in [join_assoc]. After postcomposition with an arbitrary map, we can compare the two permutations on recursion data. They agree definitionally on the vertices and edges. *)
Definition trijoin_cycle_twist_id_sym (A B C : Type)
  : trijoin_cycle A B C == trijoin_twist A C B o trijoin_id_sym A B C.
Proof.
  tapply (opyon_faithful_0gpd (A:=Type)).
  intros P f.
  pose proof (p := issect_trijoin_rec_inv f).
  intro x; refine ((p _)^ @ _ @ p _); clear p.
  generalize (trijoin_rec_inv f) as t; intro t; clear f.
  lhs napply trijoin_rec_trijoin_cycle.
  rhs napply trijoin_rec_trijoin_twist.
  rhs napply trijoin_rec_id_sym.
  revert x; refine (fmap trijoin_rec _).
  bundle_trijoinrecpath; intros; cbn.
  1-3: reflexivity.
  by triangle_ind t c a b.
Defined.
