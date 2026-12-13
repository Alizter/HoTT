From HoTT Require Import Basics Types Pointed.
From HoTT Require Import Algebra.Groups.Group Algebra.AbGroups.AbelianGroup.
From HoTT Require Import Homotopy.EMSpace Homotopy.HomotopyGroup.
From HoTT Require Import Spaces.Nat.Core Truncations.Core.
From HoTT Require Import WildCat.Equiv.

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
Definition cohomology_psusp `{Univalence}
  (n : nat) (X : pType) (G : AbGroup)
  : GroupIsomorphism (Cohomology n.+1 (psusp X) G) (Cohomology n X G).
Proof.
  apply (groupiso_pi_functor 1).
  exact (pequiv_pequiv_postcompose (pequiv_loops_em_em G n.+2)^-1*
    o*E loop_susp_adjoint X K(G, n.+3)).
Defined.
