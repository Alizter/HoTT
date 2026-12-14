From HoTT Require Import Basics Types Pointed.Core Pointed.pEquiv Pointed.pMap.
From HoTT Require Import Algebra.Groups.Group Algebra.AbGroups.AbelianGroup.
From HoTT Require Import Homotopy.Cohomology Homotopy.EMSpace Homotopy.HomotopyGroup.
From HoTT Require Import Homotopy.Wedge Spaces.Nat.Core WildCat.Core WildCat.Equiv.

Local Open Scope nat_scope.
Local Open Scope pointed_scope.

(** * Functoriality of reduced cohomology *)

(** Regard the second homotopy group as a functor to abelian groups. *)
Local Instance is0functor_abgroup_pi0 : Is0Functor (abgroup_pi 0).
Proof.
  snapply Build_Is0Functor.
  intros X Y f; exact (fmap (Pi 2) f).
Defined.

Local Instance is1functor_abgroup_pi0 : Is1Functor (abgroup_pi 0).
Proof.
  snapply Build_Is1Functor.
  - intros X Y f g p; exact (fmap2 (Pi 2) p).
  - intro X; exact (fmap_id (Pi 2) X).
  - intros X Y Z f g; exact (fmap_comp (Pi 2) f g).
Defined.

(** Reduced cohomology is contravariant in pointed spaces. *)
Definition cohomology_pullback (n : nat) (G : AbGroup)
  {X Y : pType} (f : X ->* Y)
  : Cohomology n Y G $-> Cohomology n X G
  := fmap (abgroup_pi 0) (ppmap_precompose K(G, n.+2) f).

Definition cohomology_pullback_homotopy `{Funext} (n : nat) (G : AbGroup)
  {X Y : pType} {f g : X ->* Y} (p : f ==* g)
  : cohomology_pullback n G f $== cohomology_pullback n G g
  := fmap2 (abgroup_pi 0) (ppmap_precompose_homotopy _ p).

Definition cohomology_pullback_id (n : nat) (G : AbGroup) (X : pType)
  : cohomology_pullback n G (Id X) $== Id (Cohomology n X G)
  := fmap2 (abgroup_pi 0) (ppmap_precompose_id X K(G, n.+2))
       $@ fmap_id (abgroup_pi 0) (X ->** K(G, n.+2)).

Definition cohomology_pullback_comp (n : nat) (G : AbGroup)
  {X Y Z : pType} (f : X ->* Y) (g : Y ->* Z)
  : cohomology_pullback n G (g o* f)
    $== cohomology_pullback n G f $o cohomology_pullback n G g
  := fmap2 (abgroup_pi 0) (ppmap_precompose_comp K(G, n.+2) f g)
       $@ fmap_comp (abgroup_pi 0) (ppmap_precompose K(G, n.+2) g)
            (ppmap_precompose K(G, n.+2) f).

Definition cohomology_pullback_equiv `{Funext} (n : nat) (G : AbGroup)
  {X Y : pType} (e : X <~>* Y)
  : Cohomology n Y G $<~> Cohomology n X G
  := groupiso_pi_functor 1 (pequiv_pequiv_precompose e).

(** Reduced cohomology is covariant in its abelian coefficient group. *)
Definition cohomology_coefficients `{Univalence} (n : nat) (X : pType)
  {G G' : AbGroup} (f : G $-> G')
  : Cohomology n X G $-> Cohomology n X G'
  := fmap (abgroup_pi 0) (ppmap_postcompose X (fmap (K' n.+2) f)).

Definition cohomology_coefficients_homotopy `{Univalence} (n : nat) (X : pType)
  {G G' : AbGroup} {f g : G $-> G'} (p : f $== g)
  : cohomology_coefficients n X f $== cohomology_coefficients n X g
  := fmap2 (abgroup_pi 0) (ppmap_postcompose_homotopy X (fmap2 (K' n.+2) p)).

Definition cohomology_coefficients_id `{Univalence}
  (n : nat) (X : pType) (G : AbGroup)
  : cohomology_coefficients n X (Id G) $== Id (Cohomology n X G)
  := fmap2 (abgroup_pi 0) (ppmap_postcompose_homotopy X (fmap_id (K' n.+2) G))
       $@ fmap2 (abgroup_pi 0) (ppmap_postcompose_id X K(G, n.+2))
       $@ fmap_id (abgroup_pi 0) (X ->** K(G, n.+2)).

Definition cohomology_coefficients_comp `{Univalence} (n : nat) (X : pType)
  {G G' J : AbGroup} (f : G $-> G') (g : G' $-> J)
  : cohomology_coefficients n X (g $o f)
    $== cohomology_coefficients n X g $o cohomology_coefficients n X f
  := let f' := fmap (K' n.+2) f in
     let g' := fmap (K' n.+2) g in
     fmap2 (abgroup_pi 0) (ppmap_postcompose_homotopy X (fmap_comp (K' n.+2) f g))
       $@ fmap2 (abgroup_pi 0) (ppmap_postcompose_comp X f' g')
       $@ fmap_comp (abgroup_pi 0) (ppmap_postcompose X f') (ppmap_postcompose X g').

Definition cohomology_coefficients_equiv `{Univalence} (n : nat) (X : pType)
  {G G' : AbGroup} (e : G $<~> G')
  : Cohomology n X G $<~> Cohomology n X G'
  := groupiso_pi_functor 1 (pequiv_pequiv_postcompose (emap (K' n.+2) e)).

(** The space and coefficient actions commute. *)
Definition cohomology_pullback_coefficients `{Univalence} (n : nat)
  {X Y : pType} (f : X ->* Y) {G G' : AbGroup} (g : G $-> G')
  : cohomology_coefficients n X g $o cohomology_pullback n G f
    $== cohomology_pullback n G' f $o cohomology_coefficients n Y g
  := let g' := fmap (K' n.+2) g in
     (fmap_comp (abgroup_pi 0) (ppmap_precompose K(G, n.+2) f) (ppmap_postcompose X g'))^$
       $@ fmap2 (abgroup_pi 0) (ppmap_prepostcompose f g')
       $@ fmap_comp (abgroup_pi 0) (ppmap_postcompose Y g') (ppmap_precompose K(G', n.+2) f).

(** ** Contractible spaces and binary wedges *)

(** Maps from a contractible pointed type form a contractible mapping space. *)
Definition contr_cohomology_contr `{Funext} (n : nat) (X : pType)
  (G : AbGroup) `{!Contr X}
  : Contr (Cohomology n X G).
Proof.
  change (Contr (Pi 2 (X ->** K(G, n.+2)))).
  exact (contr_pi_contr 2 (X ->** K(G, n.+2))).
Defined.

Definition cohomology_contr `{Funext} (n : nat) (X : pType)
  (G : AbGroup) `{!Contr X}
  : Cohomology n X G $<~> abgroup_trivial.
Proof.
  snapply Build_GroupIsomorphism.
  - exact (grp_trivial_corec _).
  - snapply isequiv_contr_contr.
    + exact (contr_cohomology_contr n X G).
    + exact contr_unit.
Defined.

(** Restriction to the two wedge summands is an isomorphism of groups. *)
Definition cohomology_wedge `{Funext} (n : nat) (X Y : pType) (G : AbGroup)
  : GroupIsomorphism (Cohomology n (Wedge X Y) G)
      (grp_prod (Cohomology n X G) (Cohomology n Y G))
  := grp_iso_compose (grp_iso_pi_prod (n:=1) _ _)
       (groupiso_pi_functor 1 (pequiv_pmap_wedge X Y K(G, n.+2))).
