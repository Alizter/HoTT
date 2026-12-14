Require Import Basics.Overture Basics.Tactics Basics.Nat
  Basics.PathGroupoids Basics.Equivalences.
Require Import Types.Forall Types.Paths Types.Sigma.
Require Import WildCat.Core.
Require Import Pointed.Core Pointed.Loops Pointed.pEquiv.
Require Import Spectra.Spectrum.

Local Set Universe Minimization ToSet.
Local Open Scope nat_scope.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Open Scope equiv_scope.

(** * Paths of compatible sections *)

(** The homotopies at adjacent levels must transport the compatibility witness of [f] to that of [g]. *)
Definition sfam_homotopy@{i u v | i <= u, u < v} `{Funext}
  {E : Prespectrum@{i}} {P : sFam@{i u} E} (f g : sForall P) : sFam@{i u} E
  := Build_sFam@{i u} E (fun n => pfam_phomotopy@{u u} (f.1 n) (g.1 n))
       (fun n h k =>
         transport (fun a => sfam_glue P n a (g.1 n.+1)) (path_pforall@{u u u v} h)
           (transport (sfam_glue P n (f.1 n)) (path_pforall@{u u u v} k) (f.2 n)) = g.2 n).

Definition sHomotopy@{i u v | i <= u, u < v} `{Funext}
  {E : Prespectrum@{i}} {P : sFam@{i u} E} (f g : sForall P) : Type@{u}
  := sForall (sfam_homotopy@{i u v} f g).

Definition equiv_path_sforall@{i u v | i <= u, u < v} `{Funext}
  {E : Prespectrum@{i}} {P : sFam@{i u} E} (f g : sForall P)
  : Equiv@{u u} (sHomotopy@{i u v} f g) (f = g).
Proof.
  destruct f as [f p], g as [g q].
  apply equiv_inverse.
  refine (equiv_compose'@{u u u} _ (equiv_path_sigma _ _ _)^-1).
  snapply equiv_functor_sigma'.
  - refine (equiv_compose'@{u u u} _ (equiv_apD10 _ f g)).
    exact (equiv_functor_forall_id
      (fun n => (equiv_path_pforall _ _)^-1)).
  - intro r. cbn in r. destruct r.
    refine (equiv_compose'@{u u u} _ (equiv_apD10 _ p q)).
    snapply equiv_functor_forall_id. intro n.
    cbn [sfam_homotopy sfam_glue].
    unfold path_pforall. rewrite !path_pforall_1. reflexivity.
Defined.

(** Evaluating the resulting path at a level recovers the specified pointed homotopy. *)
Definition phomotopy_path_sforall@{i u v | i <= u, u < v}
  `{Funext} {E : Prespectrum@{i}} {P : sFam@{i u} E} {f g : sForall P}
  (h : sHomotopy@{i u v} f g) (n : nat)
  : phomotopy_path (ap (fun k : sForall P => k.1 n)
      (equiv_path_sforall f g h)) = h.1 n.
Proof.
  revert h. equiv_intro (equiv_path_sforall f g)^-1 p.
  rewrite eisretr. destruct p. reflexivity.
Defined.

(** * Maps of prespectra *)

(** For ordinary maps we express the two transports in [sfam_homotopy] as pasting with the structure squares, so the second projection gives the equality of pasted squares directly. *)
Definition PrespectrumMap_homotopy@{i j u v | i <= u, j <= u, u < v}
  `{Funext} {E : Prespectrum@{i}} {F : Prespectrum@{j}}
  (f g : PrespectrumMap@{i j u v} E F) : Type@{u}
  := sForall (Build_sFam@{i u} E (fun n => pfam_phomotopy@{u u} (f.1 n) (g.1 n))
       (fun n h k => f.2 n @ ap (fun t => fmap@{v v u u} loops t o* glue E n)
         (path_pforall k)
       = ap (pmap_compose@{u u u} (glue F n)) (path_pforall h) @ g.2 n)).

Definition equiv_path_prespectrum_map@{i j u v | i <= u, j <= u, u < v}
  `{Funext} {E : Prespectrum@{i}} {F : Prespectrum@{j}}
  (f g : PrespectrumMap@{i j u v} E F)
  : Equiv@{u u} (PrespectrumMap_homotopy@{i j u v} f g) (f = g).
Proof.
  refine (equiv_compose'@{u u u} (equiv_path_sforall@{i u v} f g) _).
  snapply equiv_functor_sigma_id@{u u u u u}. intro h.
  snapply equiv_functor_forall_id@{Set u u u u}. intro n.
  refine (dpath_path_Fl (f:=pmap_compose@{u u u} (glue F n))
    (path_pforall (h n)) _ (g.2 n) oE _).
  exact (dpath_path_Fr (g:=fun t => fmap@{v v u u} loops t o* glue E n)
    (path_pforall (h n.+1)) (f.2 n) _).
Defined.

Definition phomotopy_path_prespectrum_map@{i j u v | i <= u, j <= u, u < v}
  `{Funext} {E : Prespectrum@{i}} {F : Prespectrum@{j}}
  {f g : PrespectrumMap@{i j u v} E F}
  (h : PrespectrumMap_homotopy@{i j u v} f g) (n : nat)
  : phomotopy_path (ap (fun k : PrespectrumMap@{i j u v} E F => k.1 n)
      (equiv_path_prespectrum_map f g h)) = h.1 n.
Proof.
  cbn [equiv_path_prespectrum_map equiv_compose' equiv_compose equiv_fun].
  apply (phomotopy_path_sforall@{i u v} (f:=f) (g:=g)).
Defined.

(** ** Identity and composition *)

Local Definition identity_square `{Funext} {A X : pType} (a : A ->* X)
  {i : X ->* X} (t : i ==* pmap_idmap)
  : a o* pmap_idmap = i o* a
  := path_pforall (pmap_precompose_idmap a @* (pmap_postcompose_idmap a)^*
       @* pmap_prewhisker a t^*).

Definition prespectrum_idmap@{i u v | i <= u, u < v} `{Funext}
  (E : Prespectrum@{i}) : PrespectrumMap@{i i u v} E E
  := exist@{u u} _ (fun _ => pmap_idmap)
       (fun n => identity_square@{u u u v} (glue E n)
         (fmap_id@{v v u u u u} loops (E n.+1))).

(** Paste two squares of pointed maps and adjust the bottom composite by [m].  This is the path version of [WildCat.Square.hconcat] followed by a change of bottom edge.  Using paths rather than pointed homotopies lets us apply [equiv_ap'] to either square below. *)
Local Definition paste_square@{u v | u < v} `{Funext}
  {A B C X Y Z : pType@{u}} {a : A ->* X} {b : B ->* Y} {c : C ->* Z}
  {f : A ->* B} {g : B ->* C} {d : X ->* Y} {e : Y ->* Z} {k : X ->* Z}
  (m : e o* d ==* k) (q : c o* g = e o* b) (p : b o* f = d o* a)
  : c o* (g o* f) = k o* a
  := (path_pforall@{u u u v} (pmap_compose_assoc c g f))^
       @ ap (fun h => h o* f) q
       @ path_pforall (pmap_compose_assoc e b f)
       @ ap (fun h => e o* h) p
       @ path_pforall ((pmap_compose_assoc e d a)^* @* pmap_prewhisker a m).

Definition prespectrum_compose@{i j k u v | i <= u, j <= u, k <= u, u < v}
  `{Funext} {E : Prespectrum@{i}} {F : Prespectrum@{j}} {G : Prespectrum@{k}}
  (g : PrespectrumMap@{j k u v} F G) (f : PrespectrumMap@{i j u v} E F)
  : PrespectrumMap@{i k u v} E G
  := exist@{u u} _ (fun n => g.1 n o* f.1 n)
       (fun n => paste_square@{u v} (fmap_comp loops (f.1 n.+1) (g.1 n.+1))^*
         (g.2 n) (f.2 n)).

(** ** Composition with a levelwise equivalence *)

(** On the level maps we postcompose with [g].  On the structure squares we apply postcomposition with the loop of [g] to a path, then concatenate with fixed paths.  Both operations are equivalences. *)
Definition isequiv_prespectrum_postcompose@{i j k u v | i <= u, j <= u, k <= u, u < v}
  `{Funext} {E : Prespectrum@{i}} {F : Prespectrum@{j}} {G : Prespectrum@{k}}
  (g : PrespectrumMap@{j k u v} F G) (e : forall n, IsEquiv@{u u} (g.1 n))
  : IsEquiv@{u u} (prespectrum_compose@{i j k u v} (E:=E) g).
Proof.
  refine (isequiv_functor_sigma@{u u u u u u}
    (f := fun f n => g.1 n o* f n)
    (g := fun f p => (prespectrum_compose (E:=E) g (f; p)).2)).
  - exact (equiv_isequiv (equiv_functor_forall_id (fun n =>
      pequiv_pequiv_postcompose (Build_pEquiv (g.1 n) (e n))))).
  - intro f.
    refine (isequiv_functor_forall (f:=idmap)
      (g:=fun n p => paste_square (fmap_comp loops (f n.+1) (g.1 n.+1))^* (g.2 n) p)).
    intro n. unfold paste_square.
    pose (d := pequiv_pequiv_postcompose@{u v} (A:=E n)
      (pequiv_fmap_loops@{u v} (Build_pEquiv (g.1 n.+1) (e n.+1)))).
    refine (equiv_isequiv (equiv_concat_lr _ _ oE equiv_ap' d _ _)).
Defined.

(** Infer the common universe from the mapping spaces before checking the levelwise equivalences, which may live in a smaller universe. *)
Arguments isequiv_prespectrum_postcompose {H E F G} & g e.

(** For precomposition the same levelwise equivalence acts on the maps and on the structure squares. *)
Definition isequiv_prespectrum_precompose@{i j k u v | i <= u, j <= u, k <= u, u < v}
  `{Funext} {E : Prespectrum@{i}} {F : Prespectrum@{j}} {G : Prespectrum@{k}}
  (f : PrespectrumMap@{i j u v} E F) (e : forall n, IsEquiv@{u u} (f.1 n))
  : IsEquiv@{u u} (fun g : PrespectrumMap@{j k u v} F G =>
      prespectrum_compose@{i j k u v} g f).
Proof.
  refine (isequiv_functor_sigma@{u u u u u u}
    (f := fun g n => g n o* f.1 n)
    (g := fun g q => (prespectrum_compose (G:=G) (g; q) f).2)).
  - exact (equiv_isequiv (equiv_functor_forall_id (fun n =>
      pequiv_pequiv_precompose (Build_pEquiv (f.1 n) (e n))))).
  - intro g.
    refine (isequiv_functor_forall (f:=idmap)
      (g:=fun n q => paste_square (fmap_comp loops (f.1 n.+1) (g n.+1))^* q (f.2 n))).
    intro n. unfold paste_square.
    pose (d := pequiv_pequiv_precompose@{u v} (C:=loops (G n.+1))
      (Build_pEquiv (f.1 n) (e n))).
    refine (equiv_isequiv (equiv_concat_r _ _ oE equiv_concat_r _ _ oE
      equiv_concat_lr _ _ oE equiv_ap' d _ _)).
Defined.

Arguments isequiv_prespectrum_precompose {H E F G} & f e.

(** Use the expected mapping space to infer the common universe even when the first map lives in a smaller one.  If only the middle prespectrum is large, form the composite in that larger universe first, e.g. [let h := prespectrum_compose g f in h], before checking it against a smaller mapping space. *)
Arguments prespectrum_compose {H E F G} & g f.
