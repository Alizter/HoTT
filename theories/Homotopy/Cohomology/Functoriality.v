From HoTT Require Import Basics Types Pointed.
From HoTT Require Import Algebra.Groups.Group Algebra.AbGroups.AbelianGroup.
From HoTT Require Import Homotopy.Cohomology Homotopy.EMSpace Homotopy.HomotopyGroup.
From HoTT Require Import Spaces.Nat.Core WildCat.Core WildCat.Equiv.

Local Open Scope nat_scope.
Local Open Scope pointed_scope.

(** * Functoriality of reduced cohomology *)

Local Definition ppmap_precompose (Z : pType) {X Y : pType} (f : X ->* Y)
  : (Y ->** Z) ->* (X ->** Z).
Proof.
  snapply Build_pMap.
  - exact (fun h => h o* f).
  - change (@pconst Y Z o* f = @pconst X Z).
    by pointed_reduce.
Defined.

Local Definition ppmap_postcompose (X : pType) {Y Z : pType} (f : Y ->* Z)
  : (X ->** Y) ->* (X ->** Z).
Proof.
  snapply Build_pMap.
  - exact (fun h => f o* h).
  - change (f o* @pconst X Y = @pconst X Z).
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

Local Lemma ppmap_precompose_id `{Funext} (X Z : pType)
  : ppmap_precompose Z (pmap_idmap (A:=X)) ==* pmap_idmap.
Proof.
  snapply Build_pHomotopy.
  - intro h; exact (path_pforall (pmap_precompose_idmap h)).
  - change (path_pforall (phomotopy_reflexive (@pconst X Z)) = 1%path).
    apply path_pforall_1.
Defined.

Local Lemma ppmap_postcompose_id `{Funext} (X Y : pType)
  : ppmap_postcompose X (pmap_idmap (A:=Y)) ==* pmap_idmap.
Proof.
  snapply Build_pHomotopy.
  - intro h; exact (path_pforall (pmap_postcompose_idmap h)).
  - change (path_pforall (phomotopy_reflexive (@pconst X Y)) = 1%path).
    apply path_pforall_1.
Defined.

Local Lemma ppmap_precompose_comp `{Funext} (T : pType)
  {X Y Z : pType} (f : X ->* Y) (g : Y ->* Z)
  : ppmap_precompose T (g o* f) ==* ppmap_precompose T f o* ppmap_precompose T g.
Proof.
  snapply Build_pHomotopy.
  - intro h; exact (path_pforall ((pmap_compose_assoc h g f)^*)).
  - destruct X as [X x], Y as [Y y], Z as [Z z].
    destruct f as [f pf], g as [g pg].
    change (X -> Y) in f; change (Y -> Z) in g.
    cbn in pf, pg.
    destruct pf, pg.
    exact (path_pforall_1 (f:=@pconst [X,x] T)).
Defined.

Local Lemma ppmap_postcompose_comp `{Funext} (T : pType)
  {X Y Z : pType} (f : X ->* Y) (g : Y ->* Z)
  : ppmap_postcompose T (g o* f) ==* ppmap_postcompose T g o* ppmap_postcompose T f.
Proof.
  snapply Build_pHomotopy.
  - intro h; exact (path_pforall (pmap_compose_assoc g f h)).
  - destruct X as [X x], Y as [Y y], Z as [Z z].
    destruct f as [f pf], g as [g pg].
    change (X -> Y) in f; change (Y -> Z) in g.
    cbn in pf, pg.
    destruct pf, pg.
    exact (path_pforall_1 (f:=@pconst T [Z,g (f x)])).
Defined.

Local Lemma ppmap_prepostcompose `{Funext}
  {X Y U V : pType} (f : X ->* Y) (g : U ->* V)
  : ppmap_postcompose X g o* ppmap_precompose U f
    ==* ppmap_precompose V f o* ppmap_postcompose Y g.
Proof.
  snapply Build_pHomotopy.
  - intro h; exact (path_pforall ((pmap_compose_assoc g h f)^*)).
  - destruct X as [X x], Y as [Y y], U as [U u], V as [V v].
    destruct f as [f pf], g as [g pg].
    change (X -> Y) in f; change (U -> V) in g.
    cbn in pf, pg.
    destruct pf, pg.
    exact (path_pforall_1 (f:=@pconst [X,x] [V,g u])).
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

Definition cohomology_pullback_id `{Funext} (n : nat) (G : AbGroup) (X : pType)
  : cohomology_pullback n G (pmap_idmap (A:=X)) == grp_homo_id.
Proof.
  intro a.
  exact ((fmap2 (Pi 2) (ppmap_precompose_id X K(G, n.+2)) a
    @ fmap_id (Pi 2) (X ->** K(G, n.+2)) a)%path).
Defined.

Definition cohomology_pullback_comp `{Funext} (n : nat) (G : AbGroup)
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
