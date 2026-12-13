From HoTT Require Import Basics Types Pointed.
Require Import Algebra.Groups.Group Algebra.AbGroups.AbelianGroup.
Require Import Homotopy.EMSpace Homotopy.HomotopyGroup.
Require Import Spaces.Nat.Core Spaces.Spheres Truncations.Core.
From HoTT.WildCat Require Import Equiv.

Local Open Scope nat_scope.
Local Open Scope pointed_scope.

(** * Reduced cohomology *)

(** The carrier is the set of pointed homotopy classes into [K(G, n)]. We obtain its abelian group structure as the second homotopy group of the pointed mapping space into [K(G, n.+2)]. *)
Definition Cohomology (n : nat) (X : pType) (G : AbGroup) : AbGroup
  := abgroup_pi 0 (X ->** K(G, n.+2)).

Local Definition pequiv_loops_pmap_em `{Univalence}
  (n : nat) (X : pType) (G : AbGroup)
  : loops (X ->** K(G, n.+1)) <~>* (X ->** K(G, n))
  := pequiv_pequiv_postcompose (pequiv_loops_em_em G n)^-1*
       o*E equiv_loops_ppforall (fun _ : X => K(G, n.+1)).

(** Only the carrier identification is asserted here. The group operations are defined by [abgroup_pi], without choosing an H-space multiplication. *)
Definition equiv_cohomology_tr_pmap `{Univalence}
  (n : nat) (X : pType) (G : AbGroup)
  : Cohomology n X G <~> Tr 0 (X ->* K(G, n)).
Proof.
  apply Trunc_functor_equiv.
  exact (pequiv_loops_pmap_em n X G
    o*E emap loops (pequiv_loops_pmap_em n.+1 X G)).
Defined.

(** Suspending shifts reduced cohomology by one degree. *)
Definition cohomology_susp `{Univalence}
  (n : nat) (X : pType) (G : AbGroup)
  : GroupIsomorphism (Cohomology n.+1 (psusp X) G) (Cohomology n X G).
Proof.
  apply (groupiso_pi_functor 1).
  exact (pequiv_pequiv_postcompose (pequiv_loops_em_em G n.+2)^-1*
    o*E loop_susp_adjoint X K(G, n.+3)).
Defined.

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
