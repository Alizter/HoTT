From HoTT Require Import Basics.
From HoTT.Homotopy.Join Require Import Core TriJoin JoinAssoc JoinEightGon.
From HoTT.WildCat Require Import Core Universe Equiv Yoneda
  NatTrans Bifunctor Monoidal MonoidalCycleConstruction.

(** * The symmetric monoidal structure on types under join *)

Instance symmetricbraiding_join : SymmetricBraiding Join.
Proof.
  snapply Build_SymmetricBraiding.
  - snapply Build_NatTrans.
    + intros [A B].
      exact (join_sym A B).
    + snapply Build_Is1Natural.
      intros [A B] [A' B'] [f g].
      napply join_sym_nat.
  - intros A B.
    napply join_sym_inv.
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

(** Whiskering with the outer symmetry compares the cycle associator with the original join associator. We instantiate the extra universe parameters of the cycle construction at [u] so they don't propagate to the monoidal structure. *)
Definition join_assoc_cycle (A B C : Type@{u})
  : cate_fun (associator_cycle@{v u u u u u u} Type@{u} Join
      symmetricbraiding_join trijoin_cycle trijoin_cycle_cycle_cycle
      (fun A A' B B' C C' f g h => trijoin_cycle_nat f g h) A B C)
    $== cate_fun (join_associator A B C).
Proof.
  refine (associator_cycle_unfold Type@{u} Join _ _ _ _ A B C $@ _).
  intro x.
  exact (ap (join_sym C (Join A B)) (trijoin_cycle_twist_id_sym A B C x)).
Defined.

(** Transfer both sides of the cycle pentagon to [join_associator]. *)
Instance pentagon_join : PentagonIdentity Join.
Proof.
  intros A B C D.
  exact ((join_assoc_cycle A B (Join C D)
      $@@ join_assoc_cycle (Join A B) C D)^$
    $@ pentagon_cycle@{v u u u u u u u u u u} Type@{u} Join
      symmetricbraiding_join trijoin_cycle trijoin_cycle_cycle_cycle
      (fun A A' B B' C C' f g h => trijoin_cycle_nat f g h)
      octagon_join_cycle A B C D
    $@ (fmap02 Join A (join_assoc_cycle B C D)
      $@@ join_assoc_cycle A (Join B C) D
      $@@ fmap20 Join (join_assoc_cycle A B C) D)).
Defined.

Instance ismonoidal_join : IsMonoidal Type Join Empty
  := { cat_tensor_triangle_identity := join_trianglelaw }.

Instance issymmetricmonoidal_join : IsSymmetricMonoidal Type Join Empty
  := { cat_symm_tensor_hexagon := fun A B C => hexagon_join_assoc_sym B A C }.
