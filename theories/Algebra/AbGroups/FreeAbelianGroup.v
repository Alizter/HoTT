Require Import Basics.Overture Basics.Tactics Basics.Equivalences Basics.PathGroupoids.
Require Import Types.Sigma Types.Forall Types.Paths.
Require Import Colimits.Coeq Truncations.Core.
Require Import WildCat.Core WildCat.EquivGpd WildCat.Universe.
Require Import Algebra.AbGroups.AbelianGroup Algebra.AbGroups.Abelianization.
Require Import Algebra.Groups.FreeGroup.
Require Import Spaces.List.Core.

(** * Free Abelian Groups *)

Definition FactorsThroughFreeAbGroup (S : Type) (F_S : AbGroup)
  (i : S -> F_S) (A : AbGroup) (g : S -> A) : Type
  := {f : F_S $-> A & f o i == g}.

(** Universal property of a free abelian group on a set (type). *)
Class IsFreeAbGroupOn (S : Type) (F_S : AbGroup) (i : S -> F_S)
  := contr_isfreeabgroupon :: forall (A : AbGroup) (g : S -> A),
      Contr (FactorsThroughFreeAbGroup S F_S i A g).

(** A abelian group is free if there exists a generating type on which it is a free group (a basis). *)
Class IsFreeAbGroup (F_S : AbGroup)
  := isfreegroup : {S : _ & {i : _ & IsFreeAbGroupOn S F_S i}}.

Instance isfreeabgroup_isfreeabgroupon (S : Type) (F_S : AbGroup) (i : S -> F_S)
  {H : IsFreeAbGroupOn S F_S i}
  : IsFreeAbGroup F_S
  := (S; i; H).

(** The abelianization of the free group on a set is the free abelian group. *)
Definition FreeAbGroup (S : Type) : AbGroup
  := abel (FreeGroup S).

Arguments FreeAbGroup S : simpl never.

Definition freeabgroup_in {S : Type} : S -> FreeAbGroup S
  := abel_unit o freegroup_in.

(** Use the underlying eliminators since [FreeGroup_rec] and [grp_homo_abel_rec] require the target to fit in the universe of the free group. *)
Definition FreeAbGroup_rec {S : Type} {A : AbGroup} (f : S -> A)
  : GroupHomomorphism (FreeAbGroup@{q} S) A.
Proof.
  transparent assert (g : (GroupHomomorphism (FreeGroup@{q} S) A)).
  { snapply Build_GroupHomomorphism.
    { rapply Trunc_rec.
      srapply Coeq_rec.
      1: apply words_rec, f.
      intros [[b a] c].
      apply words_rec_coh. }
    intros x y; strip_truncations.
    revert x; srapply Coeq_ind_hprop; intro x.
    revert y; srapply Coeq_ind_hprop; intro y.
    apply words_rec_pp. }
  snapply Build_GroupHomomorphism.
  { srapply (Abel_rec _ _ g).
    intros x y z.
    lhs napply grp_homo_op.
    rhs napply grp_homo_op.
    napply (ap011 _ 1).
    refine (grp_homo_op g _ _ @ _ @ (grp_homo_op g _ _)^).
    apply commutativity. }
  intro y; srapply Abel_ind_hprop; intro x.
  revert y; srapply Abel_ind_hprop; intro y.
  apply grp_homo_op.
Defined.

Definition FreeAbGroup_rec_beta_in {S : Type} {A : AbGroup} (f : S -> A)
  : FreeAbGroup_rec f o freeabgroup_in@{q _} == f
  := fun _ => idpath.

Definition FreeAbGroup_ind_homotopy {X : Type} {A : AbGroup}
  {f f' : FreeAbGroup X $-> A}
  (p : forall x, f (freeabgroup_in x) = f' (freeabgroup_in x))
  : f $== f'.
Proof.
  snapply abel_ind_homotopy.
  snapply FreeGroup_ind_homotopy.
  snapply p.
Defined.

(** The abelianization of a free group on a set is a free abelian group on that set. *)
Instance isfreeabgroupon_isabelianization_isfreegroup `{Funext}
  {S : Type} {G : Group} {A : AbGroup} (f : S -> G) (g : G $-> A)
  {H1 : IsAbelianization A g} {H2 : IsFreeGroupOn S G f}
  : IsFreeAbGroupOn S A (g o f).
Proof.
  unfold IsFreeAbGroupOn.
  intros B h.
  specialize (H2 B h).
  revert H2.
  unfold FactorsThroughFreeGroup, FactorsThroughFreeAbGroup.
  snapply contr_equiv'.
  symmetry.
  exact (equiv_functor_sigma_pb (equiv_group_precomp_isabelianization g B)).
Defined.

(** As a special case, the free abelian group is a free abelian group. *)
Instance isfreeabgroup_freeabgroup `{Funext} (S : Type)
  : IsFreeAbGroup (FreeAbGroup S).
Proof.
  exists S, freeabgroup_in.
  srapply isfreeabgroupon_isabelianization_isfreegroup.
Defined.

(** Functoriality follows from the functoriality of [abel] and [FreeGroup]. *)
Instance is0functor_freeabgroup : Is0Functor FreeAbGroup := _.
Instance is1functor_freeabgroup : Is1Functor FreeAbGroup := _.
