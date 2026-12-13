From HoTT Require Import Basics Types Pointed.
From HoTT Require Import Algebra.Groups.Group Algebra.AbGroups.AbelianGroup.
From HoTT Require Import Homotopy.Cohomology Homotopy.EMSpace.
From HoTT Require Import Homotopy.HomotopyGroup Homotopy.Suspension.
From HoTT Require Import Spaces.Nat.Core Spaces.Spheres Truncations.Core.
From HoTT Require Import Modalities.ReflectiveSubuniverse.

Local Open Scope nat_scope.
Local Open Scope pointed_scope.

(** * Reduced cohomology of spheres *)

(** The reduced cohomology of the [n]-sphere in degree [n] is [G], including [n = 0]. *)
Definition cohomology_sn `{Univalence} (n : nat) (G : AbGroup)
  : GroupIsomorphism (Cohomology n (psphere n) G) G.
Proof.
  induction n as [|n IH].
  - refine (grp_iso_compose (grp_iso_inverse (equiv_g_pi_n_em G 1)) _).
    exact (groupiso_pi_functor 1 (pmap_from_psphere_iterated_loops 0 K(G, 2))).
  - change (GroupIsomorphism (Cohomology n.+1 (psusp (psphere n)) G) G).
    exact (grp_iso_compose IH (cohomology_psusp n (psphere n) G)).
Defined.

(** Off the diagonal, desuspend the sphere and lower the degree together. The boundaries use connectedness of positive spheres and of positive-degree Eilenberg-Mac Lane spaces. *)
Local Definition contr_cohomology_sn_ne `{Univalence} (n m : nat) (G : AbGroup)
  : n <> m -> Contr (Cohomology n (psphere m) G).
Proof.
  revert m.
  induction n as [|n IH]; intros [|m] h.
  - contradiction (h idpath).
  - refine (@contr_equiv' _ _ (equiv_cohomology_tr_pmap 0 (psphere m.+1) G)^-1%equiv _).
    refine (@contr_O_contr (Tr 0) _ _).
    exact (@contr_pmap_isconnected_inO _ (Tr 0) (psphere m.+1)
      (@isconnected_susp (-1)%trunc (Sphere m)
        (is_minus_one_connected_pointed (psphere m)))
      K(G, 0) (istrunc_em (G:=G) (n:=0))).
  - refine (@contr_equiv' _ _ (equiv_cohomology_tr_pmap n.+1 (psphere 0) G)^-1%equiv _).
    exact (@contr_equiv' _ _
      (Trunc_functor_equiv 0 (pmap_from_psphere_iterated_loops 0 K(G, n.+1)))^-1%equiv
      (is0connected_em (G:=G) n)).
  - refine (@contr_equiv' _ _
      (equiv_groupisomorphism (cohomology_psusp n (psphere m) G))^-1%equiv _).
    exact (IH m (fun p => h (ap S p))).
Defined.

(** Reduced cohomology of a sphere in any other degree is the trivial group. *)
Definition cohomology_sn_ne `{Univalence} (n m : nat) (G : AbGroup) (h : n <> m)
  : GroupIsomorphism (Cohomology n (psphere m) G) abgroup_trivial.
Proof.
  refine (Build_GroupIsomorphism _ _ (grp_trivial_corec _) _).
  exact (@isequiv_contr_contr _ _ (contr_cohomology_sn_ne n m G h) contr_unit _).
Defined.
