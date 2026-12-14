From HoTT Require Import Basics Types Pointed.
From HoTT Require Import Algebra.Groups.Group Algebra.AbGroups.AbelianGroup.
From HoTT Require Import Homotopy.Cohomology Homotopy.EMSpace Homotopy.HomotopyGroup.
From HoTT Require Import Homotopy.Wedge Spaces.Nat.Core WildCat.Core WildCat.Equiv.

Local Open Scope nat_scope.
Local Open Scope pointed_scope.

(** * Functoriality of reduced cohomology *)

Local Definition ppmap_precompose (Z : pType) {X Y : pType} (f : X ->* Y)
  : (Y ->** Z) ->* (X ->** Z).
Proof.
  snapply Build_pMap.
  - exact (fun h => h o* f).
  - change (pconst (A:=Y) (B:=Z) o* f = pconst).
    by pointed_reduce.
Defined.

Local Definition ppmap_postcompose (X : pType) {Y Z : pType} (f : Y ->* Z)
  : (X ->** Y) ->* (X ->** Z).
Proof.
  snapply Build_pMap.
  - exact (fun h => f o* h).
  - change (f o* pconst (A:=X) (B:=Y) = pconst).
    by pointed_reduce.
Defined.

Local Definition ppmap_precompose_homotopy `{Funext} (Z : pType)
  {X Y : pType} {f g : X ->* Y} (p : f ==* g)
  : ppmap_precompose Z f ==* ppmap_precompose Z g
  := phomotopy_path (ap (ppmap_precompose Z) (path_pforall p)).

Local Definition ppmap_postcompose_homotopy `{Funext} (X : pType)
  {Y Z : pType} {f g : Y ->* Z} (p : f ==* g)
  : ppmap_postcompose X f ==* ppmap_postcompose X g
  := phomotopy_path (ap (ppmap_postcompose X) (path_pforall p)).

(** For the structural laws the underlying functions are judgmentally equal. It suffices to compare their pointing paths, with no use of function extensionality. *)
Local Lemma ppmap_precompose_id (X Z : pType)
  : ppmap_precompose Z (pmap_idmap (A:=X)) ==* pmap_idmap.
Proof.
  snapply Build_pHomotopy.
  - intro h; apply (ap (Build_pMap h)).
    by pointed_reduce.
  - by pointed_reduce.
Defined.

Local Lemma ppmap_postcompose_id (X Y : pType)
  : ppmap_postcompose X (pmap_idmap (A:=Y)) ==* pmap_idmap.
Proof.
  snapply Build_pHomotopy.
  - intro h; apply (ap (Build_pMap h)).
    by pointed_reduce.
  - by pointed_reduce.
Defined.

Local Lemma ppmap_precompose_comp (T : pType)
  {X Y Z : pType} (f : X ->* Y) (g : Y ->* Z)
  : ppmap_precompose T (g o* f) ==* ppmap_precompose T f o* ppmap_precompose T g.
Proof.
  snapply Build_pHomotopy.
  - intro h; apply (ap (Build_pMap (fun x => h (g (f x))))).
    by pointed_reduce.
  - by pointed_reduce.
Defined.

Local Lemma ppmap_postcompose_comp (T : pType)
  {X Y Z : pType} (f : X ->* Y) (g : Y ->* Z)
  : ppmap_postcompose T (g o* f) ==* ppmap_postcompose T g o* ppmap_postcompose T f.
Proof.
  snapply Build_pHomotopy.
  - intro h; apply (ap (Build_pMap (fun x => g (f (h x))))).
    by pointed_reduce.
  - by pointed_reduce.
Defined.

Local Lemma ppmap_prepostcompose
  {X Y U V : pType} (f : X ->* Y) (g : U ->* V)
  : ppmap_postcompose X g o* ppmap_precompose U f
    ==* ppmap_precompose V f o* ppmap_postcompose Y g.
Proof.
  snapply Build_pHomotopy.
  - intro h; apply (ap (Build_pMap (fun x => g (h (f x))))).
    by pointed_reduce.
  - by pointed_reduce.
Defined.

(** Reduced cohomology is contravariant in pointed spaces. *)
Definition cohomology_pullback (n : nat) (G : AbGroup)
  {X Y : pType} (f : X ->* Y)
  : GroupHomomorphism (Cohomology n Y G) (Cohomology n X G)
  := fmap (Pi 2) (ppmap_precompose K(G, n.+2) f).

Definition cohomology_pullback_homotopy `{Funext} (n : nat) (G : AbGroup)
  {X Y : pType} {f g : X ->* Y} (p : f ==* g)
  : cohomology_pullback n G f == cohomology_pullback n G g
  := fmap2 (Pi 2) (ppmap_precompose_homotopy _ p).

Definition cohomology_pullback_id (n : nat) (G : AbGroup) (X : pType)
  : cohomology_pullback n G (pmap_idmap (A:=X)) == grp_homo_id.
Proof.
  intro a.
  exact ((fmap2 (Pi 2) (ppmap_precompose_id X K(G, n.+2)) a
    @ fmap_id (Pi 2) (X ->** K(G, n.+2)) a)%path).
Defined.

Definition cohomology_pullback_comp (n : nat) (G : AbGroup)
  {X Y Z : pType} (f : X ->* Y) (g : Y ->* Z)
  : cohomology_pullback n G (g o* f)
    == cohomology_pullback n G f o cohomology_pullback n G g.
Proof.
  intro a.
  exact ((fmap2 (Pi 2) (ppmap_precompose_comp K(G, n.+2) f g) a
    @ fmap_comp (Pi 2) (ppmap_precompose K(G, n.+2) g)
        (ppmap_precompose K(G, n.+2) f) a)%path).
Defined.

Definition cohomology_pullback_equiv `{Funext} (n : nat) (G : AbGroup)
  {X Y : pType} (e : X <~>* Y)
  : GroupIsomorphism (Cohomology n Y G) (Cohomology n X G)
  := groupiso_pi_functor 1 (pequiv_pequiv_precompose e).

(** Reduced cohomology is covariant in its abelian coefficient group. *)
Definition cohomology_coefficients `{Univalence} (n : nat) (X : pType)
  {G G' : AbGroup} (f : GroupHomomorphism G G')
  : GroupHomomorphism (Cohomology n X G) (Cohomology n X G')
  := fmap (Pi 2) (ppmap_postcompose X (fmap (K' n.+2) f)).

Definition cohomology_coefficients_homotopy `{Univalence} (n : nat) (X : pType)
  {G G' : AbGroup} {f g : GroupHomomorphism G G'} (p : f == g)
  : cohomology_coefficients n X f == cohomology_coefficients n X g
  := fmap2 (Pi 2) (ppmap_postcompose_homotopy X (fmap2 (K' n.+2) p)).

Definition cohomology_coefficients_id `{Univalence}
  (n : nat) (X : pType) (G : AbGroup)
  : cohomology_coefficients n X (grp_homo_id (G:=G)) == grp_homo_id.
Proof.
  intro a.
  exact ((fmap2 (Pi 2) (ppmap_postcompose_homotopy X (fmap_id (K' n.+2) G)) a
    @ fmap2 (Pi 2) (ppmap_postcompose_id X K(G, n.+2)) a
    @ fmap_id (Pi 2) (X ->** K(G, n.+2)) a)%path).
Defined.

Definition cohomology_coefficients_comp `{Univalence} (n : nat) (X : pType)
  {G G' J : AbGroup} (f : GroupHomomorphism G G') (g : GroupHomomorphism G' J)
  : cohomology_coefficients n X (grp_homo_compose g f)
    == cohomology_coefficients n X g o cohomology_coefficients n X f.
Proof.
  intro a.
  pose (f' := fmap (K' n.+2) f).
  pose (g' := fmap (K' n.+2) g).
  exact ((fmap2 (Pi 2) (ppmap_postcompose_homotopy X (fmap_comp (K' n.+2) f g)) a
    @ fmap2 (Pi 2) (ppmap_postcompose_comp X f' g') a
    @ fmap_comp (Pi 2) (ppmap_postcompose X f') (ppmap_postcompose X g') a)%path).
Defined.

Definition cohomology_coefficients_equiv `{Univalence} (n : nat) (X : pType)
  {G G' : AbGroup} (e : GroupIsomorphism G G')
  : GroupIsomorphism (Cohomology n X G) (Cohomology n X G')
  := groupiso_pi_functor 1 (pequiv_pequiv_postcompose (emap (K' n.+2) e)).

(** The space and coefficient actions commute. *)
Definition cohomology_pullback_coefficients `{Univalence} (n : nat)
  {X Y : pType} (f : X ->* Y) {G G' : AbGroup} (g : GroupHomomorphism G G')
  : cohomology_coefficients n X g o cohomology_pullback n G f
    == cohomology_pullback n G' f o cohomology_coefficients n Y g.
Proof.
  intro a.
  pose (g' := fmap (K' n.+2) g).
  exact (((fmap_comp (Pi 2) (ppmap_precompose K(G, n.+2) f) (ppmap_postcompose X g') a)^
    @ fmap2 (Pi 2) (ppmap_prepostcompose f g') a
    @ fmap_comp (Pi 2) (ppmap_postcompose Y g') (ppmap_precompose K(G', n.+2) f) a)%path).
Defined.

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
  : GroupIsomorphism (Cohomology n X G) abgroup_trivial.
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
      (grp_prod (Cohomology n X G) (Cohomology n Y G)).
Proof.
  exact (grp_iso_compose (grp_iso_pi_prod (n:=1) _ _)
    (groupiso_pi_functor 1 (pequiv_pmap_wedge X Y K(G, n.+2)))).
Defined.
