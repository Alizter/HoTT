From HoTT Require Import Basics Types Pointed.
From HoTT Require Import Algebra.Groups.Group Algebra.AbGroups.AbelianGroup.
From HoTT Require Import Homotopy.Cohomology Homotopy.EMSpace.
From HoTT Require Import Homotopy.HomotopyGroup Spaces.Nat.Core Spaces.Spheres.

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

(** Maps out of [psphere m] identify reduced cohomology in degree [n] with the [(m+2)]nd homotopy group of [K(G, n.+2)]. Off the diagonal this group vanishes by truncation or connectedness. *)
Local Definition contr_cohomology_sn_ne `{Univalence} (n m : nat) (G : AbGroup)
  (h : n <> m) : Contr (Cohomology n (psphere m) G).
Proof.
  pose (e := groupiso_pi_functor 1
    (pmap_from_psphere_iterated_loops m K(G, n.+2))).
  snapply (contr_equiv' _ (equiv_groupisomorphism e)^-1%equiv).
  change (Contr (Pi m.+2 K(G, n.+2))).
  destruct (fst neq_iff_lt_or_gt h) as [lt | gt].
  - exact (contr_pi_istrunc n.+2 (nltm:=lt_succ (lt_succ lt)) K(G, n.+2)).
  - exact (contr_pi_isconnected n.+1 (mlen:=lt_succ gt) K(G, n.+2)).
Defined.

(** Reduced cohomology of a sphere in any other degree is the trivial group. *)
Definition cohomology_sn_ne `{Univalence} (n m : nat) (G : AbGroup) (h : n <> m)
  : GroupIsomorphism (Cohomology n (psphere m) G) abgroup_trivial.
Proof.
  snapply Build_GroupIsomorphism.
  - exact (grp_trivial_corec _).
  - snapply isequiv_contr_contr.
    + exact (contr_cohomology_sn_ne n m G h).
    + exact contr_unit.
Defined.
