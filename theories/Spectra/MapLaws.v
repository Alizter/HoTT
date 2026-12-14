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

(** * Composition laws for maps of prespectra *)

(** ** Identity laws *)

Section Units.
  Context `{Funext}.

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
    pointed_strictify f. pointed_strictify b.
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
    pointed_strictify a. pointed_strictify e.
    unfold left_unit, path_pforall. rewrite !path_pforall_1. reflexivity.
  Defined.

  Local Definition right_unit_start {A B Y : pType} (b : B ->* Y) (f : A ->* B)
    : (path_pforall (pmap_compose_assoc b f pmap_idmap))^
        @ path_pforall (pmap_precompose_idmap (b o* f))
      = ap (fun h => b o* h) (path_pforall (pmap_precompose_idmap f)).
  Proof.
    pointed_strictify f. pointed_strictify b.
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
    pointed_strictify a. pointed_strictify e.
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
    : Maps.paste_square@{u v} (fmap_comp loops d pmap_idmap)^*
        (Maps.identity_square b (fmap_id loops Y)) p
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
    : Maps.paste_square@{u v} (fmap_comp loops pmap_idmap d)^*
        p (Maps.identity_square a (fmap_id loops X))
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
  intro n. cbn [prespectrum_compose prespectrum_idmap sfam_glue].
  rewrite Maps.path_pforall_of_paste@{u v}.
  exact (postcompose_id_square@{u v} (glue E n) (glue F n)
    (f.1 n) (f.1 n.+1) (path_pforall (f.2 n))).
Defined.

Definition prespectrum_precompose_idmap@{i j u v | i <= u, j <= u, u < v}
  `{Funext} {E : Prespectrum@{i}} {F : Prespectrum@{j}}
  (f : PrespectrumMap@{i j u v} E F)
  : prespectrum_compose@{i i j u v} f (prespectrum_idmap@{i u v} E) = f.
Proof.
  apply equiv_path_prespectrum_map@{i j u v}.
  snrefine (exist@{u u} _ (fun n => pmap_precompose_idmap (f.1 n)) _).
  intro n. cbn [prespectrum_compose prespectrum_idmap sfam_glue].
  rewrite Maps.path_pforall_of_paste@{u v}.
  exact (precompose_id_square@{u v} (glue E n) (glue F n)
    (f.1 n) (f.1 n.+1) (path_pforall (f.2 n))).
Defined.

(** ** Associativity *)

Section Associativity.
  Context `{Funext}.

  Local Abbreviation assoc h g f := (path_pforall (pmap_compose_assoc h g f)).

  (** With a reflexive comparison the last part of a pasted square is simply the inverse associator. *)
  Local Definition paste_end {A X Y Z : pType} (a : A ->* X) (d : X ->* Y) (e : Y ->* Z)
    : path_pforall ((pmap_compose_assoc e d a)^*
        @* pmap_prewhisker a (reflexivity (e o* d))) = (assoc e d a)^.
  Proof.
    pointed_strictify a. pointed_strictify d. pointed_strictify e.
    unfold path_pforall. rewrite !path_pforall_1. reflexivity.
  Defined.

  (** Slide a reassociation [t] past the whiskered square [p]. *)
  Local Definition slide {U V : Type} {D E : U -> V} (t : D == E)
    {x y : U} (p : x = y) {w z : V}
    (l : w = D x) (r : w = E x) (s : D y = z) (u : E y = z)
    (e : l @ t x = r) (d : s = t y @ u)
    : l @ (ap D p @ s) = r @ (ap E p @ u).
  Proof.
    rewrite d, (concat_A_pp t p), concat_p_pp, e. reflexivity.
  Defined.

  Local Ltac pointed_pentagon f g h k :=
    clear - f g h k;
    pointed_strictify f; pointed_strictify g; pointed_strictify h; pointed_strictify k;
    unfold path_pforall; rewrite !path_pforall_1; reflexivity.

  (** For ordinary pasting, slide the associator past each of the three squares in turn.  The four remaining goals are pentagons of pointed maps; each reduces to reflexivity for strictly pointed maps. *)
  Local Definition paste_assoc_refl@{u v | u < v} {A B C D X Y Z W : pType@{u}}
    {a : A ->* X} {b : B ->* Y} {c : C ->* Z} {d : D ->* W}
    {f : A ->* B} {g : B ->* C} {h : C ->* D}
    {i : X ->* Y} {j : Y ->* Z} {k : Z ->* W}
    (r : d o* h = k o* c) (q : c o* g = j o* b) (p : b o* f = i o* a)
    : Maps.paste_square@{u v} (reflexivity ((k o* j) o* i))
        (Maps.paste_square@{u v} (reflexivity (k o* j)) r q) p
        @ ap (fun t => t o* a) (assoc k j i)
      = ap (fun t => d o* t) (assoc h g f)
        @ Maps.paste_square@{u v} (reflexivity (k o* (j o* i))) r
            (Maps.paste_square@{u v} (reflexivity (j o* i)) q p).
  Proof.
    unfold Maps.paste_square. rewrite !paste_end, !ap_pp.
    rewrite <- (ap_compose' (fun t : C ->* W => t o* g) (fun t => t o* f) r).
    rewrite <- (ap_compose' (fun t : B ->* Z => k o* t) (fun t => t o* f) q).
    rewrite <- (ap_compose' (fun t : B ->* Z => t o* f) (fun t => k o* t) q).
    rewrite <- (ap_compose' (fun t : A ->* Y => j o* t) (fun t => k o* t) p).
    rewrite !concat_pp_p.
    lhs napply concat_p_pp. rhs napply concat_p_pp.
    refine (slide (fun t : C ->* W => assoc t g f) r _ _ _ _ _ _).
    1: pointed_pentagon f g h d.
    rhs napply concat_p_pp. rhs napply concat_p_pp.
    refine (slide (fun t : B ->* Z => assoc k t f) q _ _ _ _ _ _).
    1: pointed_pentagon f g c k.
    lhs napply concat_p_pp. rhs napply concat_p_pp.
    refine (slide (fun t : A ->* Y => assoc k j t) p _ _ _ _ _ _).
    1: pointed_pentagon f b j k.
    pointed_pentagon a i j k.
  Defined.

  (** Paste the three squares
<<
       f       g       h
    A ---> B ---> C ---> D
  a |  p   | b q  | c r  | d
    v      v      v      v
    X ---> Y ---> Z ---> W
       i       j       k
>>
  The comparisons [m] and [n] replace the bottom composites [k o* j] and [j o* i] by [kj] and [ji].  Then [m'] and [n'] compare the resulting triple composites with [l] and [l'].  The coherence [s] says that these comparisons agree along [t]. *)
  Local Definition paste_assoc@{u v | u < v} {A B C D X Y Z W : pType@{u}}
    {a : A ->* X} {b : B ->* Y} {c : C ->* Z} {d : D ->* W}
    {f : A ->* B} {g : B ->* C} {h : C ->* D}
    {i : X ->* Y} {j : Y ->* Z} {k : Z ->* W}
    {kj : Y ->* W} {ji : X ->* Z} {l l' : X ->* W}
    (m : k o* j ==* kj) (n : j o* i ==* ji)
    (m' : kj o* i ==* l) (n' : k o* ji ==* l') (t : l = l')
    (s : path_pforall (pmap_prewhisker i m @* m') @ t
      = path_pforall (pmap_compose_assoc k j i @* pmap_postwhisker k n @* n'))
    (r : d o* h = k o* c) (q : c o* g = j o* b) (p : b o* f = i o* a)
    : Maps.paste_square@{u v} m' (Maps.paste_square@{u v} m r q) p
        @ ap (fun v => v o* a) t
      = ap (fun v => d o* v) (assoc h g f)
        @ Maps.paste_square@{u v} n' r (Maps.paste_square@{u v} n q p).
  Proof.
    revert kj m ji n l m' l' n' t s.
    do 4 napply phomotopy_ind. intros t s.
    assert (t = assoc k j i) as e.
    { clear - k j i t s.
      pointed_strictify i. pointed_strictify j. pointed_strictify k.
      unfold path_pforall in s. rewrite path_pforall_1, concat_1p in s.
      exact s. }
    rewrite e. exact (paste_assoc_refl@{u v} r q p).
  Defined.
End Associativity.

Definition prespectrum_compose_assoc@{i j k l u v | i <= u, j <= u, k <= u, l <= u, u < v}
  `{Funext} {E : Prespectrum@{i}} {F : Prespectrum@{j}}
  {G : Prespectrum@{k}} {K : Prespectrum@{l}}
  (h : PrespectrumMap@{k l u v} G K) (g : PrespectrumMap@{j k u v} F G)
  (f : PrespectrumMap@{i j u v} E F)
  : prespectrum_compose (prespectrum_compose h g) f
    = prespectrum_compose h (prespectrum_compose g f).
Proof.
  apply equiv_path_prespectrum_map@{i l u v}.
  snrefine (exist@{u u} _ (fun n => pmap_compose_assoc (h.1 n) (g.1 n) (f.1 n)) _).
  intro n. cbn [prespectrum_compose sfam_glue].
  rewrite !Maps.path_pforall_of_paste@{u v}.
  refine (whiskerL _ (ap_compose' (fun t => fmap@{v v u u} loops t)
    (fun t => t o* glue E n) _) @ _).
  exact (paste_assoc@{u v} (fmap_comp loops (g.1 n.+1) (h.1 n.+1))^*
    (fmap_comp loops (f.1 n.+1) (g.1 n.+1))^* _ _ _
    (fmap_comp_loops_assoc (h.1 n.+1) (g.1 n.+1) (f.1 n.+1))
    (path_pforall (h.2 n)) (path_pforall (g.2 n)) (path_pforall (f.2 n))).
Defined.

(** As for [prespectrum_compose], infer the common universe from the goal before checking a possibly smaller [h]. *)
Arguments prespectrum_compose_assoc {H E F G K} & h g f.
