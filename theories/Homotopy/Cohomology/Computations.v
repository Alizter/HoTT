From HoTT Require Import Basics Types Pointed.
From HoTT Require Import Algebra.Groups.Group Algebra.AbGroups.AbelianGroup.
From HoTT Require Import Homotopy.Cohomology Homotopy.EMSpace.
From HoTT Require Import Homotopy.HomotopyGroup Homotopy.Wedge.

Local Open Scope nat_scope.
Local Open Scope pointed_scope.

(** * Reduced cohomology of contractible pointed types and binary wedges *)

Definition contr_cohomology_contr `{Funext} (n : nat) (X : pType)
  (G : AbGroup) `{!Contr X}
  : Contr (Cohomology n X G).
Proof.
  change (Contr (Pi 2 (X ->** K(G, n.+2)))).
  exact (contr_pi_contr 2 (X ->** K(G, n.+2))).
Defined.

Definition cohomology_contr `{Funext} (n : nat) (X : pType)
  (G : AbGroup) `{!Contr X}
  : GroupIsomorphism (Cohomology n X G) abgroup_trivial.
Proof.
  pose proof (contr_cohomology_contr n X G) as c.
  snapply Build_GroupIsomorphism.
  - exact (grp_trivial_corec _).
  - exact (@isequiv_contr_contr _ _ c _ _).
Defined.

Local Definition pequiv_pmap_wedge `{Funext} (X Y Z : pType)
  : (Wedge X Y ->** Z) <~>* ((X ->** Z) * (Y ->** Z)).
Proof.
  snapply Build_pEquiv'.
  - refine (equiv_adjointify
      (fun f => (f o* wedge_inl, f o* wedge_inr))
      (fun fg => wedge_rec (fst fg) (snd fg)) _ _).
    + intros [f g].
      exact (path_prod' (path_pforall (wedge_rec_beta_inl f g))
                        (path_pforall (wedge_rec_beta_inr f g))).
    + intro f; apply path_pforall.
      exact (wedge_up X Y Z _ _ (wedge_rec_beta_inl _ _) (wedge_rec_beta_inr _ _)).
  - exact (path_prod' (path_pforall (postcompose_pconst wedge_inl))
                      (path_pforall (postcompose_pconst wedge_inr))).
Defined.

(** Restriction to the two wedge summands is an isomorphism of groups. *)
Definition cohomology_wedge `{Funext} (n : nat) (X Y : pType) (G : AbGroup)
  : GroupIsomorphism (Cohomology n (Wedge X Y) G)
      (grp_prod (Cohomology n X G) (Cohomology n Y G)).
Proof.
  exact (grp_iso_compose (grp_iso_pi_prod (n:=1) _ _)
    (groupiso_pi_functor 1 (pequiv_pmap_wedge X Y K(G, n.+2)))).
Defined.
