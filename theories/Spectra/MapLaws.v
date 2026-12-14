Require Import Basics.Overture Basics.PathGroupoids Basics.Equivalences
  Basics.Nat Basics.Tactics.
Require Import WildCat.Core.
Require Import Pointed.Core Pointed.Loops.
Require Import Spectra.Spectrum Spectra.Maps.

Local Set Universe Minimization ToSet.
Local Open Scope nat_scope.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Open Scope equiv_scope.

(** * Identity laws for maps of prespectra *)

Section Units.
  Context `{Funext}.

  (** As in [pointed_reduce_pmap], but leave the paths in the goal folded for [path_pforall_1]. *)
  Local Ltac strictify f Y :=
    let y := fresh in let p := fresh in
    destruct Y as [Y y], f as [f p]; cbn in f, p; destruct p.

  (** Induct on a pointed homotopy with fixed target, rather than fixed source as in [phomotopy_ind]. *)
  Local Ltac reduce_unit i t :=
    let p := fresh in
    revert t; equiv_intro (equiv_path_pforall i pmap_idmap)^-1 p;
    revert i p; napply paths_ind_r.

  Local Definition left_unit {A X : pType} {i : X ->* X}
    (t : i ==* pmap_idmap) (a : A ->* X)
    : i o* a = a
    := path_pforall (pmap_prewhisker a t @* pmap_postcompose_idmap a).

  Local Definition left_unit_start {A B Y : pType} (b : B ->* Y) (f : A ->* B)
    {i : Y ->* Y} (t : i ==* pmap_idmap)
    : (path_pforall (pmap_compose_assoc b pmap_idmap f))^
        @ ap (fun h => h o* f) (Maps.identity_square b t)
        @ path_pforall (pmap_compose_assoc i b f) @ left_unit t (b o* f)
      = ap (fun h => b o* h) (path_pforall (pmap_postcompose_idmap f)).
  Proof.
    reduce_unit i t.
    strictify f B. strictify b Y.
    unfold Maps.identity_square, left_unit, path_pforall.
    rewrite !path_pforall_1. reflexivity.
  Defined.

  Local Definition left_unit_end {A X Y : pType} (a : A ->* X) (d : X ->* Y)
    {i : Y ->* Y} (t : i ==* pmap_idmap) {e : X ->* Y}
    (m : i o* d ==* e) (r : e = d) (s : path_pforall m @ r = left_unit t d)
    : path_pforall ((pmap_compose_assoc i d a)^* @* pmap_prewhisker a m)
        @ ap (fun h => h o* a) r = left_unit t (d o* a).
  Proof.
    destruct r. rewrite concat_p1 in s.
    unfold left_unit, path_pforall in s.
    apply (equiv_inj (equiv_path_pforall _ _)) in s.
    revert m s. napply paths_ind_r.
    reduce_unit i t.
    strictify a X. strictify e Y.
    unfold left_unit, path_pforall. rewrite !path_pforall_1. reflexivity.
  Defined.

  Local Definition right_unit_start {A B Y : pType} (b : B ->* Y) (f : A ->* B)
    : (path_pforall (pmap_compose_assoc b f pmap_idmap))^
        @ path_pforall (pmap_precompose_idmap (b o* f))
      = ap (fun h => b o* h) (path_pforall (pmap_precompose_idmap f)).
  Proof.
    strictify f B. strictify b Y.
    unfold path_pforall. rewrite !path_pforall_1. reflexivity.
  Defined.

  Local Definition right_unit_end {A X Y : pType} (a : A ->* X) (d : X ->* Y)
    {i : X ->* X} (t : i ==* pmap_idmap) {e : X ->* Y}
    (m : d o* i ==* e) (r : e = d)
    (s : path_pforall m @ r = path_pforall
      (pmap_postwhisker d t @* pmap_precompose_idmap d))
    : path_pforall (pmap_compose_assoc d a pmap_idmap)
        @ ap (fun h => d o* h) (Maps.identity_square a t)
        @ path_pforall ((pmap_compose_assoc d i a)^* @* pmap_prewhisker a m)
        @ ap (fun h => h o* a) r = path_pforall (pmap_precompose_idmap (d o* a)).
  Proof.
    destruct r. rewrite concat_p1 in s.
    unfold path_pforall in s.
    apply (equiv_inj (equiv_path_pforall _ _)) in s.
    revert m s. napply paths_ind_r.
    reduce_unit i t.
    strictify a X. strictify e Y.
    unfold Maps.identity_square, path_pforall. rewrite !path_pforall_1. reflexivity.
  Defined.

  (** In each unit law the original structure square is whiskered by a map homotopic to the identity.  The two ends of the pasted square are handled by the lemmas above, leaving naturality of that homotopy. *)
  Local Definition unit_paste {U : Type} {D : U -> U} (t : D == idmap)
    {x y w z : U} (p : x = y) (l : w = D x) (r : D y = z) (s : z = y)
    (k : w = x) (h : l @ t x = k) (g : r @ s = t y)
    : l @ ap D p @ r @ s = k @ p.
  Proof.
    rewrite concat_pp_p, g, concat_pp_p, (concat_A1p t p), concat_p_pp, h.
    reflexivity.
  Defined.

  Local Definition postcompose_id_square@{u v | u < v} {A B X Y : pType@{u}}
    (a : A ->* loops X) (b : B ->* loops Y) (f : A ->* B) (d : X ->* Y)
    (p : b o* f = fmap loops d o* a)
    : Maps.compose_square@{u v} (Maps.identity_square b (fmap_id loops Y)) p
        @ ap (fun h => fmap loops h o* a) (path_pforall (pmap_postcompose_idmap d))
      = ap (fun h => b o* h) (path_pforall (pmap_postcompose_idmap f)) @ p.
  Proof.
    refine (whiskerL _ (ap_compose' (fun h : X ->* Y => fmap loops h)
      (fun h : loops X ->* loops Y => h o* a) _) @ _).
    exact (unit_paste (left_unit (fmap_id loops Y)) p _ _ _ _
      (left_unit_start b f (fmap_id loops Y))
      (left_unit_end a (fmap loops d) (fmap_id loops Y) _ _
        (fmap_comp_loops_idmap_l d))).
  Defined.

  Local Definition precompose_id_square@{u v | u < v} {A B X Y : pType@{u}}
    (a : A ->* loops X) (b : B ->* loops Y) (f : A ->* B) (d : X ->* Y)
    (p : b o* f = fmap loops d o* a)
    : Maps.compose_square@{u v} p (Maps.identity_square a (fmap_id loops X))
        @ ap (fun h => fmap loops h o* a) (path_pforall (pmap_precompose_idmap d))
      = ap (fun h => b o* h) (path_pforall (pmap_precompose_idmap f)) @ p.
  Proof.
    refine (whiskerL _ (ap_compose' (fun h : X ->* Y => fmap loops h)
      (fun h : loops X ->* loops Y => h o* a) _) @ _).
    refine (whiskerR (whiskerR (concat_pp_p _ _ _) _ @ concat_pp_p _ _ _) _ @ _).
    exact (unit_paste (fun h => path_pforall (pmap_precompose_idmap h))
      p _ _ _ _ (right_unit_start b f)
      (right_unit_end a (fmap loops d) (fmap_id loops X) _ _
        (fmap_comp_loops_idmap_r d))).
  Defined.
End Units.

Definition prespectrum_postcompose_idmap@{i j u v | i <= u, j <= u, u < v}
  `{Funext} {E : Prespectrum@{i}} {F : Prespectrum@{j}}
  (f : PrespectrumMap@{i j u v} E F)
  : prespectrum_compose@{i j j u v} (prespectrum_idmap@{j u v} F) f = f.
Proof.
  apply equiv_path_prespectrum_map@{i j u v}.
  snrefine (exist@{u u} _ (fun n => pmap_postcompose_idmap (f.1 n)) _).
  exact (fun n => postcompose_id_square@{u v} (glue E n) (glue F n)
    (f.1 n) (f.1 n.+1) (f.2 n)).
Defined.

Definition prespectrum_precompose_idmap@{i j u v | i <= u, j <= u, u < v}
  `{Funext} {E : Prespectrum@{i}} {F : Prespectrum@{j}}
  (f : PrespectrumMap@{i j u v} E F)
  : prespectrum_compose@{i i j u v} f (prespectrum_idmap@{i u v} E) = f.
Proof.
  apply equiv_path_prespectrum_map@{i j u v}.
  snrefine (exist@{u u} _ (fun n => pmap_precompose_idmap (f.1 n)) _).
  exact (fun n => precompose_id_square@{u v} (glue E n) (glue F n)
    (f.1 n) (f.1 n.+1) (f.2 n)).
Defined.
