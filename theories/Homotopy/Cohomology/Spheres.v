From HoTT Require Import Basics Types Pointed.
From HoTT Require Import Algebra.Groups.Group Algebra.AbGroups.AbelianGroup.
From HoTT Require Import Homotopy.Cohomology Homotopy.EMSpace Homotopy.HomotopyGroup.
From HoTT Require Import Spaces.Nat.Core Spaces.Spheres.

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
    exact (grp_iso_compose IH (cohomology_susp n (psphere n) G)).
Defined.
