From HoTT Require Import Basics Types.Arrow Types.Forall Types.Paths Types.Prod Types.Sigma.
From HoTT Require Import Colimits.Pushout Limits.Pullback.

Local Open Scope path_scope.

(** A commuting boundary is the equality between its two composites.
    The arguments are the top, bottom, left and right paths. *)
Local Definition Boundary {Z : Type} {a00 a10 a01 a11 : Z}
  (t : a00 = a10) (b : a01 = a11) (l : a00 = a01) (r : a10 = a11)
  := t @ r = l @ b.

Local Definition retype_boundary {Z : Type} {a00 a10 a01 a11 : Z}
  {t t' : a00 = a10} {b b' : a01 = a11}
  {l l' : a00 = a01} {r r' : a10 = a11}
  (et : t = t') (eb : b = b') (el : l = l') (er : r = r')
  : Boundary t b l r <~> Boundary t' b' l' r'.
Proof. destruct et, eb, el, er; exact equiv_idmap. Defined.

Local Definition change_boundary_ends {Z : Type} {a00 a10 a01 a11 : Z}
  {t t' : a00 = a10} {b b' : a01 = a11}
  {l : a00 = a01} {r : a10 = a11}
  (et : t = t') (eb : b = b') : Boundary t b l r <~> Boundary t' b' l r
  := retype_boundary et eb 1 1.

Local Definition transpose_boundary {Z : Type} {a00 a10 a01 a11 : Z}
  {t : a00 = a10} {b : a01 = a11} {l : a00 = a01} {r : a10 = a11}
  : Boundary t b l r <~> Boundary l r t b
  := equiv_path_inverse _ _.

Local Definition ap_boundary {Z W : Type} (k : Z -> W) {a00 a10 a01 a11 : Z}
  {t : a00 = a10} {b : a01 = a11} {l : a00 = a01} {r : a10 = a11}
  (s : Boundary t b l r) : Boundary (ap k t) (ap k b) (ap k l) (ap k r)
  := (ap_pp k t r)^ @ ap (ap k) s @ ap_pp k l b.

Definition PushoutHomotopyData
  {A B C Z : Type} (f : A -> B) (g : A -> C)
  (u v : Pushout f g -> Z) :=
  { l : forall b : B, u (pushl b) = v (pushl b) &
  { r : forall c : C, u (pushr c) = v (pushr c) &
  forall a : A, Boundary (l (f a)) (r (g a))
    (ap u (pglue a)) (ap v (pglue a)) } }.

Local Definition equiv_homotopy_pathover {X Z : Type} {u v : X -> Z}
  {x y : X} (p : x = y) (l : u x = v x) (r : u y = v y)
  : (transport (fun z => u z = v z) p l = r)
    <~> Boundary l r (ap u p) (ap v p).
Proof.
  destruct p.
  exact equiv_p1_1q.
Defined.

Definition pushout_homotopy_restrict
  {A B C Z : Type} (f : A -> B) (g : A -> C)
  (u v : Pushout f g -> Z) (h : u == v)
  : PushoutHomotopyData f g u v :=
  (fun b => h (pushl b);
   fun c => h (pushr c);
   fun a => equiv_homotopy_pathover (pglue a) _ _ (apD h (pglue a))).

Definition pushout_homotopy_extend
  {A B C Z : Type} (f : A -> B) (g : A -> C)
  (u v : Pushout f g -> Z) (d : PushoutHomotopyData f g u v)
  : u == v :=
  Pushout_ind (fun z => u z = v z) d.1 d.2.1
    (fun a => (equiv_homotopy_pathover (pglue a)
       (d.1 (f a)) (d.2.1 (g a)))^-1 (d.2.2 a)).

Definition equiv_pushout_homotopy_restrict {fe : Funext}
  {A B C Z : Type} (f : A -> B) (g : A -> C)
  (u v : Pushout f g -> Z)
  : (u == v) <~> PushoutHomotopyData f g u v.
Proof.
  snapply (equiv_adjointify (pushout_homotopy_restrict f g u v)
                            (pushout_homotopy_extend f g u v)).
  - intros [l [r a]]; unfold pushout_homotopy_restrict, pushout_homotopy_extend.
    snapply path_sigma'; [reflexivity|].
    snapply path_sigma'; [reflexivity|].
    apply path_forall; intro x.
    set (psi := fun y : A =>
      (equiv_homotopy_pathover (pglue y) (l (f y)) (r (g y)))^-1 (a y)).
    change (equiv_homotopy_pathover (pglue x) (l (f x)) (r (g x))
      (apD (Pushout_ind (fun z => u z = v z) l r psi) (pglue x)) = a x).
    rewrite (Pushout_ind_beta_pglue (fun z => u z = v z) l r psi x).
    exact (eisretr (equiv_homotopy_pathover (pglue x) (l (f x)) (r (g x))) (a x)).
  - intro h; apply path_forall.
    snapply Pushout_ind.
    1,2: reflexivity.
    intro x.
    unfold pushout_homotopy_restrict, pushout_homotopy_extend.
    rewrite transport_paths_FlFr_D, Pushout_ind_beta_pglue.
    pose (e := equiv_homotopy_pathover (pglue x) (h (pushl (f x))) (h (pushr (g x)))).
    change ((e^-1 (e (apD h (pglue x))))^ @ 1 @ apD h (pglue x) = 1).
    rewrite (eissect e (apD h (pglue x))).
    hott_simpl.
Defined.

Local Lemma homotopy_pathover_postcompose {X Z W : Type}
  (k : Z -> W) {u v : X -> Z} (h : u == v)
  {x y : X} (p : x = y)
  : equiv_homotopy_pathover (u := k o u) (v := k o v)
      p (ap k (h x)) (ap k (h y)) (apD (fun x => ap k (h x)) p)
    = retype_boundary 1 1 (ap_compose u k p)^ (ap_compose v k p)^
        (ap_boundary k (equiv_homotopy_pathover p (h x) (h y) (apD h p))).
Proof.
  destruct p.
  change (equiv_p1_1q (idpath (ap k (h x))) =
    ap_boundary k (equiv_p1_1q (idpath (h x)))).
  destruct (h x); reflexivity.
Defined.

Definition postcompose_homotopy_data {A B C Z W : Type}
  {f : A -> B} {g : A -> C} {u v : Pushout f g -> Z} (k : Z -> W)
  (d : PushoutHomotopyData f g u v)
  : PushoutHomotopyData f g (k o u) (k o v) :=
  (fun b => ap k (d.1 b);
   fun c => ap k (d.2.1 c);
   fun a => retype_boundary 1 1 (ap_compose u k (pglue a))^ (ap_compose v k (pglue a))^
      (ap_boundary k (d.2.2 a))).

Lemma pushout_homotopy_restrict_postcompose {fe : Funext}
  {A B C Z W : Type}
  (f : A -> B) (g : A -> C) (u v : Pushout f g -> Z) (k : Z -> W)
  (h : u == v)
  : pushout_homotopy_restrict f g (k o u) (k o v) (fun a => ap k (h a))
    = postcompose_homotopy_data k (pushout_homotopy_restrict f g u v h).
Proof.
  unfold pushout_homotopy_restrict, postcompose_homotopy_data.
  snapply path_sigma'; [reflexivity|].
  snapply path_sigma'; [reflexivity|].
  apply path_forall; intro x.
  exact (homotopy_pathover_postcompose k h (pglue x)).
Defined.

Definition equiv_bicocone_square_transpose {Z : Type}
  {a00 a04 a40 a44 b00 b04 b40 b44 : Z}
  (H00 : a00 = b00) (H04 : a04 = b04)
  (H40 : a40 = b40) (H44 : a44 = b44)
  (l : b00 = b40) (r : b04 = b44)
  (t : a00 = a04) (b : a40 = a44)
  : Boundary ((H00 @ l) @ H40^) ((H04 @ r) @ H44^) t b
    <~> Boundary ((H00^ @ t) @ H04) ((H40^ @ b) @ H44) l r.
Proof.
  destruct H00, H04, H40, H44.
  refine (change_boundary_ends ((concat_p1 (1 @ t) @ concat_1p t)^)
                  ((concat_p1 (1 @ b) @ concat_1p b)^) oE transpose_boundary oE _).
  exact (change_boundary_ends (concat_p1 (1 @ l) @ concat_1p l)
                (concat_p1 (1 @ r) @ concat_1p r)).
Defined.

Local Definition ap_bc_left {Z W : Type} (k : Z -> W)
  {a0 a1 a2 a3 : Z} (p : a0 = a1) (q : a1 = a2) (r : a3 = a2)
  : ap k (p @ q @ r^) = ap k p @ ap k q @ (ap k r)^.
Proof. destruct r, q, p; reflexivity. Defined.

Local Definition bc_source_transpose
  {X00 X04 X40 X44 Z : Type}
  (m00 : X00 -> Z) (m04 : X04 -> Z)
  (m40 : X40 -> Z) (m44 : X44 -> Z)
  {x00 y00 : X00} {x04 y04 : X04}
  {x40 y40 : X40} {x44 y44 : X44}
  (p00 : x00 = y00) (p04 : x04 = y04)
  (p40 : x40 = y40) (p44 : x44 = y44)
  (l : m00 y00 = m40 y40) (r : m04 y04 = m44 y44)
  (t : m00 x00 = m04 x04) (b : m40 x40 = m44 x44)
  : Boundary (ap m00 p00 @ l @ (ap m40 p40)^)
               (ap m04 p04 @ r @ (ap m44 p44)^) t b
    <~> Boundary (ap m00 p00^ @ t @ (ap m04 p04^)^)
                    (ap m40 p40^ @ b @ (ap m44 p44^)^) l r.
Proof.
  destruct p00, p04, p40, p44.
  exact (equiv_bicocone_square_transpose 1 1 1 1 l r t b).
Defined.

Local Definition bc_source_postcompose
  {X00 X04 X40 X44 Z : Type}
  (m00 : X00 -> Z) (m04 : X04 -> Z)
  (m40 : X40 -> Z) (m44 : X44 -> Z)
  {x00 y00 : X00} {x04 y04 : X04}
  {x40 y40 : X40} {x44 y44 : X44}
  (p00 : x00 = y00) (p04 : x04 = y04)
  (p40 : x40 = y40) (p44 : x44 = y44)
  (l : m00 y00 = m40 y40) (r : m04 y04 = m44 y44)
  (t : m00 x00 = m04 x04) (b : m40 x40 = m44 x44)
  {W : Type} (k : Z -> W)
  (s : Boundary (ap m00 p00 @ l @ (ap m40 p40)^)
                  (ap m04 p04 @ r @ (ap m44 p44)^) t b)
  : Boundary (ap (k o m00) p00 @ ap k l @ (ap (k o m40) p40)^)
               (ap (k o m04) p04 @ ap k r @ (ap (k o m44) p44)^)
               (ap k t) (ap k b).
Proof.
  refine (change_boundary_ends _ _ (ap_boundary k s)).
  - exact (ap_bc_left k (ap m00 p00) l (ap m40 p40)
     @ concat2 (concat2 (ap_compose m00 k p00)^ 1)
         (ap (fun r => r^) (ap_compose m40 k p40)^)).
  - exact (ap_bc_left k (ap m04 p04) r (ap m44 p44)
     @ concat2 (concat2 (ap_compose m04 k p04)^ 1)
         (ap (fun r => r^) (ap_compose m44 k p44)^)).
Defined.

Local Lemma bc_source_transpose_postcompose
  {X00 X04 X40 X44 Z W : Type} (k : Z -> W)
  (m00 : X00 -> Z) (m04 : X04 -> Z)
  (m40 : X40 -> Z) (m44 : X44 -> Z)
  {x00 y00 : X00} {x04 y04 : X04}
  {x40 y40 : X40} {x44 y44 : X44}
  (p00 : x00 = y00) (p04 : x04 = y04)
  (p40 : x40 = y40) (p44 : x44 = y44)
  (l : m00 y00 = m40 y40) (r : m04 y04 = m44 y44)
  (t : m00 x00 = m04 x04) (b : m40 x40 = m44 x44)
  (s : Boundary (ap m00 p00 @ l @ (ap m40 p40)^)
                  (ap m04 p04 @ r @ (ap m44 p44)^) t b)
  : bc_source_transpose (k o m00) (k o m04) (k o m40) (k o m44)
       p00 p04 p40 p44 (ap k l) (ap k r) (ap k t) (ap k b)
       (bc_source_postcompose m00 m04 m40 m44 p00 p04 p40 p44 l r t b k s)
    = bc_source_postcompose m00 m40 m04 m44 p00^ p40^ p04^ p44^ t b l r k
        (bc_source_transpose m00 m04 m40 m44 p00 p04 p40 p44 l r t b s).
Proof.
  destruct p00, p04, p40, p44.
  unfold bc_source_postcompose; cbn [bc_source_transpose ap ap_compose inverse concat2].
  revert s.
  equiv_intro
    (change_boundary_ends (l:=t) (r:=b)
       (concat_p1 (1 @ l) @ concat_1p l)^
       (concat_p1 (1 @ r) @ concat_1p r)^) s.
  revert s; destruct t, l, r; intro s.
  unfold Boundary in s; revert s.
  equiv_intro (equiv_1p_q1 (p:=b) (q:=idpath (m00 x00))) s.
  revert b s; apply paths_ind_r; reflexivity.
Defined.

Local Definition RecData {A B C : Type} (f : A -> B) (g : A -> C) (Z : Type)
  := {p : (B -> Z) * (C -> Z) & forall a : A, fst p (f a) = snd p (g a)}.

Definition normalized_bicocone
  {A00 A02 A04 A20 A22 A24 A40 A42 A44 : Type}
  {f01 : A02 -> A00} {f03 : A02 -> A04}
  {f10 : A20 -> A00} {f12 : A22 -> A02} {f14 : A24 -> A04}
  {f21 : A22 -> A20} {f23 : A22 -> A24}
  {f30 : A20 -> A40} {f32 : A22 -> A42} {f34 : A24 -> A44}
  {f41 : A42 -> A40} {f43 : A42 -> A44}
  (H11 : f01 o f12 == f10 o f21) (H13 : f03 o f12 == f14 o f23)
  (H31 : f41 o f32 == f30 o f21) (H33 : f43 o f32 == f34 o f23)
  (Z : Type) :=
  { l : RecData f10 f30 Z &
  { r : RecData f14 f34 Z &
  { t : forall a : A02, fst l.1 (f01 a) = fst r.1 (f03 a) &
  { b : forall a : A42, snd l.1 (f41 a) = snd r.1 (f43 a) &
  forall a : A22,
    Boundary
      (ap (fst l.1) (H11 a) @ l.2 (f21 a) @ (ap (snd l.1) (H31 a))^)
      (ap (fst r.1) (H13 a) @ r.2 (f23 a) @ (ap (snd r.1) (H33 a))^)
      (t (f12 a)) (b (f32 a)) }}}}.

Definition postcompose_bicocone
  {A00 A02 A04 A20 A22 A24 A40 A42 A44 : Type}
  {f01 : A02 -> A00} {f03 : A02 -> A04}
  {f10 : A20 -> A00} {f12 : A22 -> A02} {f14 : A24 -> A04}
  {f21 : A22 -> A20} {f23 : A22 -> A24}
  {f30 : A20 -> A40} {f32 : A22 -> A42} {f34 : A24 -> A44}
  {f41 : A42 -> A40} {f43 : A42 -> A44}
  (H11 : f01 o f12 == f10 o f21) (H13 : f03 o f12 == f14 o f23)
  (H31 : f41 o f32 == f30 o f21) (H33 : f43 o f32 == f34 o f23)
  {Z W : Type} (k : Z -> W)
  : normalized_bicocone H11 H13 H31 H33 Z -> normalized_bicocone H11 H13 H31 H33 W.
Proof.
  intros [[[l00 l40] h20] [[[r04 r44] h24] [h02 [h42 s]]]].
  snrefine (((k o l00, k o l40); (fun a => ap k (h20 a)));
            ((k o r04, k o r44); (fun a => ap k (h24 a)));
            (fun a => ap k (h02 a));
            (fun a => ap k (h42 a)); _).
  intro a; cbn.
  exact (bc_source_postcompose l00 r04 l40 r44
    (H11 a) (H13 a) (H31 a) (H33 a)
    (h20 (f21 a)) (h24 (f23 a)) (h02 (f12 a)) (h42 (f32 a)) k (s a)).
Defined.

(** Encode the outer pushout before decoding either inner pushout. *)
Local Definition outer_bicocone {A B C : Type} {f : A -> B} {g : A -> C}
  {L R : Type} (left : Pushout f g -> L) (right : Pushout f g -> R) (Z : Type)
  := { l : L -> Z & { r : R -> Z &
    PushoutHomotopyData f g (l o left) (r o right) } }.

Definition equiv_outer_bicocone {fe : Funext}
  {A B C : Type} {f : A -> B} {g : A -> C}
  {L R : Type} (left : Pushout f g -> L) (right : Pushout f g -> R) (Z : Type)
  : (Pushout left right -> Z) <~> outer_bicocone left right Z.
Proof.
  refine (_ oE equiv_pushout_unrec left right Z).
  refine (_ oE (equiv_sigma_prod' (fun l r => l o left == r o right))^-1).
  apply equiv_functor_sigma_id; intro l.
  apply equiv_functor_sigma_id; intro r.
  exact (equiv_pushout_homotopy_restrict f g (l o left) (r o right)).
Defined.

Local Definition postcompose_outer_bicocone {A B C : Type} {f : A -> B} {g : A -> C}
  {L R : Type} (left : Pushout f g -> L) (right : Pushout f g -> R)
  {Z W : Type} (k : Z -> W)
  : outer_bicocone left right Z -> outer_bicocone left right W :=
  fun d => (k o d.1; k o d.2.1; postcompose_homotopy_data k d.2.2).

Lemma equiv_outer_bicocone_postcompose {fe : Funext}
  {A B C : Type} {f : A -> B} {g : A -> C}
  {L R : Type} (left : Pushout f g -> L) (right : Pushout f g -> R)
  {Z W : Type} (k : Z -> W) (u : Pushout left right -> Z)
  : equiv_outer_bicocone left right W (k o u)
    = postcompose_outer_bicocone left right k (equiv_outer_bicocone left right Z u).
Proof.
  change (((k o (u o pushl); k o (u o pushr);
     pushout_homotopy_restrict f g (k o u o pushl o left) (k o u o pushr o right)
       (fun a => ap (k o u) (pglue a))) : outer_bicocone left right W)
    = (k o (u o pushl); k o (u o pushr);
     postcompose_homotopy_data k
       (pushout_homotopy_restrict f g (u o pushl o left) (u o pushr o right)
         (fun a => ap u (pglue a))))).
  snapply path_sigma'; [reflexivity|].
  snapply path_sigma'; [reflexivity|].
  rewrite !transport_1.
  refine (_ @ pushout_homotopy_restrict_postcompose f g
    (u o pushl o left) (u o pushr o right) k (fun a => ap u (pglue a))).
  apply (ap (pushout_homotopy_restrict f g
    (k o u o pushl o left) (k o u o pushr o right))).
  apply path_forall; intro a.
  exact (ap_compose u k (pglue a)).
Defined.

Definition ap_split_target {A B X Z W : Type}
  (l : A -> X) (r : B -> X) (u : X -> Z) (k : Z -> W)
  {a a' : A} {b b' : B} (p : a = a') (q : b = b')
  (m : l a' = r b')
  : ap k (ap (u o l) p @ ap u m @ (ap (u o r) q)^)
    = ap ((k o u) o l) p @ ap k (ap u m) @ (ap ((k o u) o r) q)^.
Proof.
  refine (ap_bc_left k (ap (u o l) p) (ap u m) (ap (u o r) q) @ _).
  exact (concat2 (concat2 (ap_compose (u o l) k p)^ 1)
    (ap inverse (ap_compose (u o r) k q)^)).
Defined.

Definition ap_split_glue {A B X Z : Type}
  (l : A -> X) (r : B -> X) {a a' : A} {b b' : B}
  (p : a = a') (q : b = b') (m : l a' = r b')
  (v : l a = r b) (beta : v = ap l p @ m @ (ap r q)^)
  (u : X -> Z)
  : ap u v = ap (u o l) p @ ap u m @ (ap (u o r) q)^.
Proof.
  refine (ap (ap u) beta @ ap_bc_left u (ap l p) m (ap r q) @ _).
  exact (concat2 (concat2 (ap_compose l u p)^ 1)
    (ap inverse (ap_compose r u q)^)).
Defined.

Lemma ap_split_glue_postcompose {A B X Z W : Type}
  (l : A -> X) (r : B -> X) {a a' : A} {b b' : B}
  (p : a = a') (q : b = b') (m : l a' = r b')
  (v : l a = r b) (beta : v = ap l p @ m @ (ap r q)^)
  (u : X -> Z) (k : Z -> W)
  : ap_split_glue l r p q m v beta (k o u)
      @ concat2 (concat2 1 (ap_compose u k m)) 1
    = ap_compose u k v @ ap (ap k) (ap_split_glue l r p q m v beta u)
      @ ap_split_target l r u k p q m.
Proof.
  destruct p, q.
  revert v beta; apply paths_ind_r.
  unfold ap_split_glue, ap_split_target; cbn [ap ap_compose inverse concat2].
  revert m; generalize (l a) (r b); intros x y m; destruct m; reflexivity.
Defined.

Lemma ap_compose_assoc_paths {A B C D : Type} (f : A -> B) (g : B -> C)
  (k : C -> D) {x y : A} (p : x = y)
  : ap_compose f (k o g) p @ ap_compose g k (ap f p)
    = ap_compose (g o f) k p @ ap (ap k) (ap_compose f g p).
Proof. destruct p; reflexivity. Defined.

Lemma boundary_normalization_postcompose
  {Z W : Type} (k : Z -> W)
  {a00 a10 a01 a11 : Z}
  {t : a00 = a10} {b : a01 = a11}
  {l l' : a00 = a01} {r r' : a10 = a11}
  (s : Boundary t b l r) (el : l = l') (er : r = r')
  {lA lB lC : k a00 = k a01} {rA rB rC : k a10 = k a11}
  (hal : ap k l = lA) (har : ap k r = rA)
  (hbl : lA = lB) (hbr : rA = rB)
  (hcl : lB = lC) (hcr : rB = rC)
  (dl : ap k l' = lC) (dr : ap k r' = rC)
  (kl : (hal @ hbl) @ hcl = ap (ap k) el @ dl)
  (kr : (har @ hbr) @ hcr = ap (ap k) er @ dr)
  : change_boundary_ends hcl hcr
      (change_boundary_ends hbl hbr (transpose_boundary^-1 (retype_boundary 1 1 hal har (ap_boundary k s))))
    = change_boundary_ends dl dr (ap_boundary k (change_boundary_ends el er (transpose_boundary^-1 s))).
Proof.
  destruct el, er, hal, har, hbl, hbr, hcl, hcr.
  assert (pl : 1 = dl) by exact (kl @ concat_1p dl).
  assert (pr : 1 = dr) by exact (kr @ concat_1p dr).
  destruct pl, pr.
  revert s; destruct t, l, r; intro s.
  unfold Boundary in s; revert s.
  equiv_intro (equiv_p1_1q (p:=idpath a00) (q:=b)) s.
  revert b s; apply paths_ind; reflexivity.
Defined.

Section DirectColumns.
  Context {fe : Funext}.
  Context {A00 A02 A04 A20 A22 A24 A40 A42 A44 : Type}
    {f01 : A02 -> A00} {f03 : A02 -> A04}
    {f10 : A20 -> A00} {f12 : A22 -> A02} {f14 : A24 -> A04}
    {f21 : A22 -> A20} {f23 : A22 -> A24}
    {f30 : A20 -> A40} {f32 : A22 -> A42} {f34 : A24 -> A44}
    {f41 : A42 -> A40} {f43 : A42 -> A44}
    (H11 : f01 o f12 == f10 o f21) (H13 : f03 o f12 == f14 o f23)
    (H31 : f41 o f32 == f30 o f21) (H33 : f43 o f32 == f34 o f23).

  Let left := functor_pushout f21 f01 f41 H11 H31.
  Let right := functor_pushout f23 f03 f43 H13 H33.

  Definition column_map_glue
    {A B C A' B' C' Z : Type} {f : A -> B} {g : A -> C}
    {f' : A' -> B'} {g' : A' -> C'}
    (h : A -> A') (k : B -> B') (l : C -> C')
    (p : k o f == f' o h) (q : l o g == g' o h)
    (u : Pushout f' g' -> Z) (a : A)
    : ap (u o functor_pushout h k l p q) (pglue a)
      = ap (u o pushl) (p a) @ ap u (pglue (h a)) @ (ap (u o pushr) (q a))^.
  Proof.
    exact (ap_compose (functor_pushout h k l p q) u (pglue a)
     @ ap_split_glue (@pushl _ _ _ f' g') (@pushr _ _ _ f' g')
         (p a) (q a) (pglue (h a))
         (ap (functor_pushout h k l p q) (pglue a))
         (functor_pushout_beta_pglue (h:=h) (k:=k) (l:=l) (p:=p) (q:=q) a
            @ concat2 1 (ap_V pushr (q a))) u).
  Defined.

  Lemma column_map_glue_postcompose
    {A B C A' B' C' Z W : Type} {f : A -> B} {g : A -> C}
    {f' : A' -> B'} {g' : A' -> C'}
    (h : A -> A') (k : B -> B') (l : C -> C')
    (p : k o f == f' o h) (q : l o g == g' o h)
    (u : Pushout f' g' -> Z) (m : Z -> W) (a : A)
    : column_map_glue h k l p q (m o u) a
        @ concat2 (concat2 1 (ap_compose u m (pglue (h a)))) 1
      = ap_compose (u o functor_pushout h k l p q) m (pglue a)
        @ ap (ap m) (column_map_glue h k l p q u a)
        @ ap_split_target (@pushl _ _ _ f' g') (@pushr _ _ _ f' g') u m
            (p a) (q a) (pglue (h a)).
  Proof.
    unfold column_map_glue.
    refine (concat_pp_p _ _ _ @ _).
    refine (ap (fun z => ap_compose (functor_pushout h k l p q) (m o u)
      (pglue a) @ z) (ap_split_glue_postcompose (@pushl _ _ _ f' g')
        (@pushr _ _ _ f' g') (p a) (q a) (pglue (h a)) _ _ u m) @ _).
    refine ((concat_pp_p _ _ _)^ @ concat2 (concat_pp_p _ _ _)^ 1 @ _).
    refine (concat2 (concat2
      (ap_compose_assoc_paths (functor_pushout h k l p q) u m (pglue a)) 1) 1 @ _).
    refine (concat2 (concat_pp_p _ _ _) 1 @ _).
    exact (concat2 (concat2 1 (ap_pp (ap m) _ _)^) 1).
  Defined.

  Definition equiv_normalize_outer_bicocone (Z : Type)
    : outer_bicocone left right Z <~> normalized_bicocone H11 H13 H31 H33 Z.
  Proof.
    apply (equiv_functor_sigma' (equiv_pushout_unrec f10 f30 Z)); intro l.
    apply (equiv_functor_sigma' (equiv_pushout_unrec f14 f34 Z)); intro r.
    apply equiv_functor_sigma_id; intro t.
    apply equiv_functor_sigma_id; intro b.
    apply equiv_functor_forall_id; intro a.
    exact (change_boundary_ends (column_map_glue f21 f01 f41 H11 H31 l a)
                  (column_map_glue f23 f03 f43 H13 H33 r a) oE transpose_boundary^-1).
  Defined.

  Local Definition column_square_family {Z : Type}
    (l00 : A00 -> Z) (l40 : A40 -> Z) (r04 : A04 -> Z) (r44 : A44 -> Z)
    (l : forall a, l00 (f10 a) = l40 (f30 a))
    (r : forall a, r04 (f14 a) = r44 (f34 a))
    (t : forall a, l00 (f01 a) = r04 (f03 a))
    (b : forall a, l40 (f41 a) = r44 (f43 a)) :=
    forall a : A22, Boundary
      (ap l00 (H11 a) @ l (f21 a) @ (ap l40 (H31 a))^)
      (ap r04 (H13 a) @ r (f23 a) @ (ap r44 (H33 a))^)
      (t (f12 a)) (b (f32 a)).

  Local Definition assemble_normalized {Z : Type}
    (l00 : A00 -> Z) (l40 : A40 -> Z) (r04 : A04 -> Z) (r44 : A44 -> Z)
    (l : forall a, l00 (f10 a) = l40 (f30 a))
    (r : forall a, r04 (f14 a) = r44 (f34 a))
    (t : forall a, l00 (f01 a) = r04 (f03 a))
    (b : forall a, l40 (f41 a) = r44 (f43 a))
    (s : column_square_family l00 l40 r04 r44 l r t b)
    : normalized_bicocone H11 H13 H31 H33 Z :=
    (((l00,l40);l); ((r04,r44);r); t; b; s).

  Local Lemma assemble_normalized_middle_path {Z : Type}
    (l00 : A00 -> Z) (l40 : A40 -> Z) (r04 : A04 -> Z) (r44 : A44 -> Z)
    {l l' : forall a, l00 (f10 a) = l40 (f30 a)}
    {r r' : forall a, r04 (f14 a) = r44 (f34 a)}
    {t : forall a, l00 (f01 a) = r04 (f03 a)}
    {b : forall a, l40 (f41 a) = r44 (f43 a)}
    (dl : l = l') (dr : r = r')
    (s : column_square_family l00 l40 r04 r44 l r t b)
    (s' : column_square_family l00 l40 r04 r44 l' r' t b)
    (e : forall a, change_boundary_ends (concat2 (concat2 1 (apD10 dl (f21 a))) 1)
                    (concat2 (concat2 1 (apD10 dr (f23 a))) 1) (s a) = s' a)
    : assemble_normalized l00 l40 r04 r44 l r t b s =
      assemble_normalized l00 l40 r04 r44 l' r' t b s'.
  Proof.
    destruct dl, dr.
    exact (ap (assemble_normalized l00 l40 r04 r44 l r t b) (path_forall s s' e)).
  Defined.

  Definition column_postcompose_bicocone {Z W : Type} (k : Z -> W)
    : normalized_bicocone H11 H13 H31 H33 Z -> normalized_bicocone H11 H13 H31 H33 W.
  Proof.
    intros [[[l00 l40] h20] [[[r04 r44] h24] [h02 [h42 s]]]].
    refine (assemble_normalized (k o l00) (k o l40) (k o r04) (k o r44)
      (fun a => ap k (h20 a)) (fun a => ap k (h24 a))
      (fun a => ap k (h02 a)) (fun a => ap k (h42 a)) _).
    intro a.
    exact (change_boundary_ends
      (ap_bc_left k (ap l00 (H11 a)) (h20 (f21 a)) (ap l40 (H31 a))
       @ concat2 (concat2 (ap_compose l00 k (H11 a))^ 1)
           (ap inverse (ap_compose l40 k (H31 a))^))
      (ap_bc_left k (ap r04 (H13 a)) (h24 (f23 a)) (ap r44 (H33 a))
       @ concat2 (concat2 (ap_compose r04 k (H13 a))^ 1)
           (ap inverse (ap_compose r44 k (H33 a))^))
      (ap_boundary k (s a))).
  Defined.
  Local Lemma cancel_outer_composite {X : Type} {x y z v w : X}
    (a : x = y) (b : x = z) (c : z = w) (d : y = v) (e : v = w)
    (h : b @ c = a @ d @ e)
    : (a^ @ b) @ c = d @ e.
  Proof.
    destruct a.
    exact (concat2 (concat_1p b) 1 @ h @ concat2 (concat_1p d) 1).
  Defined.

  Lemma equiv_normalize_outer_bicocone_postcompose {Z W : Type} (k : Z -> W)
    (d : outer_bicocone left right Z)
    : equiv_normalize_outer_bicocone W (postcompose_outer_bicocone left right k d) =
      column_postcompose_bicocone k (equiv_normalize_outer_bicocone Z d).
  Proof.
    destruct d as [l [r [t [b s]]]].
    change (assemble_normalized ((k o l) o pushl) ((k o l) o pushr)
      ((k o r) o pushl) ((k o r) o pushr)
      (fun x => ap (k o l) (pglue x)) (fun x => ap (k o r) (pglue x))
      (fun x => ap k (t x)) (fun x => ap k (b x))
      (fun a => change_boundary_ends
         (column_map_glue f21 f01 f41 H11 H31 (k o l) a)
         (column_map_glue f23 f03 f43 H13 H33 (k o r) a)
         (transpose_boundary^-1 (retype_boundary 1 1
           (ap_compose (l o left) k (pglue a))^
           (ap_compose (r o right) k (pglue a))^ (ap_boundary k (s a)))))
      = assemble_normalized ((k o l) o pushl) ((k o l) o pushr)
      ((k o r) o pushl) ((k o r) o pushr)
      (fun x => ap k (ap l (pglue x))) (fun x => ap k (ap r (pglue x)))
      (fun x => ap k (t x)) (fun x => ap k (b x))
      (fun a => change_boundary_ends
         (ap_split_target pushl pushr l k (H11 a) (H31 a) (pglue (f21 a)))
         (ap_split_target pushl pushr r k (H13 a) (H33 a) (pglue (f23 a)))
         (ap_boundary k (change_boundary_ends
           (column_map_glue f21 f01 f41 H11 H31 l a)
           (column_map_glue f23 f03 f43 H13 H33 r a) (transpose_boundary^-1 (s a)))))).
    apply (assemble_normalized_middle_path ((k o l) o pushl) ((k o l) o pushr)
      ((k o r) o pushl) ((k o r) o pushr)
      (path_forall _ _ (fun x => ap_compose l k (pglue x)))
      (path_forall _ _ (fun x => ap_compose r k (pglue x)))).
    intro a.
    rewrite !apD10_path_forall.
    apply boundary_normalization_postcompose.
    - exact (cancel_outer_composite _ _ _ _ _
        (column_map_glue_postcompose f21 f01 f41 H11 H31 l k a)).
    - exact (cancel_outer_composite _ _ _ _ _
        (column_map_glue_postcompose f23 f03 f43 H13 H33 r k a)).
  Defined.

  Definition equiv_bicocone_columns_unrec (Z : Type)
    : (Pushout left right -> Z) <~> normalized_bicocone H11 H13 H31 H33 Z
    := equiv_normalize_outer_bicocone Z oE equiv_outer_bicocone left right Z.
  Lemma equiv_bicocone_columns_unrec_postcompose {Z W : Type}
    (k : Z -> W) (u : Pushout left right -> Z)
    : equiv_bicocone_columns_unrec W (k o u) =
      column_postcompose_bicocone k (equiv_bicocone_columns_unrec Z u).
  Proof.
    exact (ap (equiv_normalize_outer_bicocone W)
        (equiv_outer_bicocone_postcompose left right k u)
      @ equiv_normalize_outer_bicocone_postcompose k (equiv_outer_bicocone left right Z u)).
  Defined.
End DirectColumns.

Definition equiv_of_natural_mapping_out {A B : Type}
  (e : forall Z : Type, (A -> Z) <~> (B -> Z))
  (nat : forall (Z W : Type) (k : Z -> W) (u : A -> Z),
    e W (k o u) = k o e Z u) : B <~> A.
Proof.
  pose (f := e A idmap).
  apply (Build_Equiv _ _ f).
  apply isequiv_isequiv_precompose.
  all: exact (isequiv_homotopic (e _) (fun k => nat A _ k idmap)).
Defined.

Local Lemma equiv_inverse_natural_local {A B A' B' : Type}
  (e : A <~> B) (e' : A' <~> B') (f : A -> A') (g : B -> B')
  (nat : forall a, e' (f a) = g (e a)) (b : B)
  : e'^-1 (g b) = f (e^-1 b).
Proof.
  apply (equiv_inj e').
  refine (eisretr e' _ @ (ap g (eisretr e b))^ @ _).
  exact (nat (e^-1 b))^.
Defined.

Local Definition equiv_conj_natural
  {A B C D A' B' C' D' : Type}
  (eA : A <~> B) (eA' : A' <~> B')
  (eD : D <~> C) (eD' : D' <~> C')
  (T : B <~> C) (T' : B' <~> C')
  (a : A -> A') (b : B -> B') (c : C -> C') (d : D -> D')
  (hA : forall x, eA' (a x) = b (eA x))
  (hT : forall x, T' (b x) = c (T x))
  (hD : forall x, eD' (d x) = c (eD x))
  (x : A)
  : (eD'^-1 oE T' oE eA') (a x) = d ((eD^-1 oE T oE eA) x)
  := ap (eD'^-1 o T') (hA x)
     @ ap (eD'^-1) (hT (eA x))
     @ equiv_inverse_natural_local eD eD' d c hD (T (eA x)).

Section AssembleThreeByThree.
  Context {fe : Funext}.
  Context {A00 A02 A04 A20 A22 A24 A40 A42 A44 : Type}
    {f01 : A02 -> A00} {f03 : A02 -> A04}
    {f10 : A20 -> A00} {f12 : A22 -> A02} {f14 : A24 -> A04}
    {f21 : A22 -> A20} {f23 : A22 -> A24}
    {f30 : A20 -> A40} {f32 : A22 -> A42} {f34 : A24 -> A44}
    {f41 : A42 -> A40} {f43 : A42 -> A44}
    (H11 : f01 o f12 == f10 o f21) (H13 : f03 o f12 == f14 o f23)
    (H31 : f41 o f32 == f30 o f21) (H33 : f43 o f32 == f34 o f23).

  Let bicocone_cols (Z : Type) := normalized_bicocone H11 H13 H31 H33 Z.
  Let bicocone_rows (Z : Type) :=
    normalized_bicocone (fun a => (H11 a)^) (fun a => (H31 a)^)
      (fun a => (H13 a)^) (fun a => (H33 a)^) Z.

  Local Definition reordered_bicocone (Z : Type) :=
    { t : RecData f01 f03 Z &
    { b : RecData f41 f43 Z &
    { l : forall a : A20, fst t.1 (f10 a) = fst b.1 (f30 a) &
    { r : forall a : A24, snd t.1 (f14 a) = snd b.1 (f34 a) &
    forall a : A22,
      Boundary
        (ap (fst t.1) (H11 a) @ l (f21 a) @ (ap (fst b.1) (H31 a))^)
        (ap (snd t.1) (H13 a) @ r (f23 a) @ (ap (snd b.1) (H33 a))^)
        (t.2 (f12 a)) (b.2 (f32 a)) }}}}.

  Definition equiv_bicocone_transpose (Z : Type)
    : bicocone_cols Z <~> bicocone_rows Z.
  Proof.
    refine (_ oE (_ : bicocone_cols Z <~> reordered_bicocone Z)).
    2: {
      snapply equiv_adjointify.
      - intros [[[a00 a40] l] [[[a04 a44] r] [t [b s]]]].
        exact (((a00,a04); t); ((a40,a44); b); l; r; s).
      - intros [[[a00 a04] t] [[[a40 a44] b] [l [r s]]]].
        exact (((a00,a40); l); ((a04,a44); r); t; b; s).
      - intros [[[a00 a04] t] [[[a40 a44] b] [l [r s]]]]; reflexivity.
      - intros [[[a00 a40] l] [[[a04 a44] r] [t [b s]]]]; reflexivity. }
    unfold reordered_bicocone, bicocone_rows, normalized_bicocone.
    apply equiv_functor_sigma_id; intro t.
    apply equiv_functor_sigma_id; intro b.
    apply equiv_functor_sigma_id; intro l.
    apply equiv_functor_sigma_id; intro r.
    apply equiv_functor_forall_id; intro a.
    exact (bc_source_transpose (fst t.1) (snd t.1) (fst b.1) (snd b.1)
      (H11 a) (H13 a) (H31 a) (H33 a)
      (l (f21 a)) (r (f23 a)) (t.2 (f12 a)) (b.2 (f32 a))).
  Defined.

  Local Definition postcompose_columns {Z W : Type} (k : Z -> W)
    : bicocone_cols Z -> bicocone_cols W
    := postcompose_bicocone H11 H13 H31 H33 k.

  Local Definition postcompose_rows {Z W : Type} (k : Z -> W)
    : bicocone_rows Z -> bicocone_rows W
    := postcompose_bicocone (fun a => (H11 a)^) (fun a => (H31 a)^)
      (fun a => (H13 a)^) (fun a => (H33 a)^) k.

  Lemma equiv_bicocone_transpose_postcompose {Z W : Type} (k : Z -> W)
    (c : bicocone_cols Z)
    : equiv_bicocone_transpose W (postcompose_columns k c)
      = postcompose_rows k (equiv_bicocone_transpose Z c).
  Proof.
    destruct c as [[[m00 m40] l] [[[m04 m44] r] [t [b s]]]].
    pose (pack := fun
      (h : forall a : A22,
        Boundary
          (ap (k o m00) (H11 a)^ @ ap k (t (f12 a)) @ (ap (k o m04) (H13 a)^)^)
          (ap (k o m40) (H31 a)^ @ ap k (b (f32 a)) @ (ap (k o m44) (H33 a)^)^)
          (ap k (l (f21 a))) (ap k (r (f23 a))))
      => (((k o m00, k o m04); (fun a => ap k (t a)));
          ((k o m40, k o m44); (fun a => ap k (b a)));
          (fun a => ap k (l a)); (fun a => ap k (r a)); h) : bicocone_rows W).
    refine (ap pack _).
    apply path_forall; intro a.
    exact (bc_source_transpose_postcompose k m00 m04 m40 m44
      (H11 a) (H13 a) (H31 a) (H33 a)
      (l (f21 a)) (r (f23 a)) (t (f12 a)) (b (f32 a)) (s a)).
  Defined.

  Local Definition as_col_left := functor_pushout f21 f01 f41 H11 H31.
  Local Definition as_col_right := functor_pushout f23 f03 f43 H13 H33.
  Local Definition as_row_top := functor_pushout f12 f10 f14
    (fun a => (H11 a)^) (fun a => (H13 a)^).
  Local Definition as_row_bottom := functor_pushout f32 f30 f34
    (fun a => (H31 a)^) (fun a => (H33 a)^).
  Local Definition C := Pushout as_col_left as_col_right.
  Local Definition R := Pushout as_row_top as_row_bottom.
  Local Definition e_col := equiv_bicocone_columns_unrec H11 H13 H31 H33.
  Local Definition e_row := equiv_bicocone_columns_unrec
    (fun a => (H11 a)^) (fun a => (H31 a)^) (fun a => (H13 a)^) (fun a => (H33 a)^).
  Local Definition row_data (Z : Type) :=
    normalized_bicocone (fun a => (H11 a)^) (fun a => (H31 a)^)
      (fun a => (H13 a)^) (fun a => (H33 a)^) Z.
  Local Definition T := equiv_bicocone_transpose.
  Local Definition post_col {Z W : Type} (k : Z -> W)
    := postcompose_bicocone H11 H13 H31 H33 k.
  Local Definition post_row {Z W : Type} (k : Z -> W)
    := postcompose_bicocone (fun a => (H11 a)^) (fun a => (H31 a)^)
         (fun a => (H13 a)^) (fun a => (H33 a)^) k.

  Local Definition maps_3x3 (Z : Type) : (C -> Z) <~> (R -> Z)
    := (e_row Z)^-1 oE T Z oE e_col Z.

  Local Definition col_natural (Z W : Type) (k : Z -> W) (u : C -> Z)
    := equiv_bicocone_columns_unrec_postcompose H11 H13 H31 H33 k u.

  Local Definition row_natural (Z W : Type) (k : Z -> W) (u : R -> Z)
    := equiv_bicocone_columns_unrec_postcompose
      (fun a => (H11 a)^) (fun a => (H31 a)^) (fun a => (H13 a)^) (fun a => (H33 a)^) k u.

  Local Definition maps_3x3_natural (Z W : Type) (k : Z -> W) (u : C -> Z)
    : maps_3x3 W (k o u) = k o maps_3x3 Z u
    := equiv_conj_natural (e_col Z) (e_col W) (e_row Z) (e_row W) (T Z) (T W)
      (fun u => k o u) (post_col k) (post_row k) (fun u => k o u)
      (col_natural Z W k) (equiv_bicocone_transpose_postcompose k)
      (row_natural Z W k) u.

  Definition equiv_pushout_three_by_three : R <~> C
    := @equiv_of_natural_mapping_out C R maps_3x3 maps_3x3_natural.

  Lemma equiv_pushout_three_by_three_corner00 (a : A00)
    : equiv_pushout_three_by_three (pushl (pushl a)) = pushl (pushl a).
  Proof.
    exact (ap (fun d : row_data C => fst d.1.1 a)
      (eisretr (e_row C) (T C (e_col C idmap)))).
  Defined.

  Lemma equiv_pushout_three_by_three_corner04 (a : A04)
    : equiv_pushout_three_by_three (pushl (pushr a)) = pushr (pushl a).
  Proof.
    exact (ap (fun d : row_data C => snd d.1.1 a)
      (eisretr (e_row C) (T C (e_col C idmap)))).
  Defined.

  Lemma equiv_pushout_three_by_three_corner40 (a : A40)
    : equiv_pushout_three_by_three (pushr (pushl a)) = pushl (pushr a).
  Proof.
    exact (ap (fun d : row_data C => fst d.2.1.1 a)
      (eisretr (e_row C) (T C (e_col C idmap)))).
  Defined.

  Lemma equiv_pushout_three_by_three_corner44 (a : A44)
    : equiv_pushout_three_by_three (pushr (pushr a)) = pushr (pushr a).
  Proof.
    exact (ap (fun d : row_data C => snd d.2.1.1 a)
      (eisretr (e_row C) (T C (e_col C idmap)))).
  Defined.
End AssembleThreeByThree.

(** ** Direct row-first and column-first comparison maps

    These maps and their corner computations do not use function extensionality. No inverse law for these direct maps is asserted here. *)

Section DirectThreeByThreeDecoder.
  Context {A00 A02 A04 A20 A22 A24 A40 A42 A44 : Type}
    {f01 : A02 -> A00} {f03 : A02 -> A04}
    {f10 : A20 -> A00} {f12 : A22 -> A02} {f14 : A24 -> A04}
    {f21 : A22 -> A20} {f23 : A22 -> A24}
    {f30 : A20 -> A40} {f32 : A22 -> A42} {f34 : A24 -> A44}
    {f41 : A42 -> A40} {f43 : A42 -> A44}
    (H11 : f01 o f12 == f10 o f21) (H13 : f03 o f12 == f14 o f23)
    (H31 : f41 o f32 == f30 o f21) (H33 : f43 o f32 == f34 o f23).

  Let left := functor_pushout f21 f01 f41 H11 H31.
  Let right := functor_pushout f23 f03 f43 H13 H33.

  Local Definition rec_glue {Z : Type}
    {A B C A' B' C' : Type} {f : A -> B} {g : A -> C}
    {f' : A' -> B'} {g' : A' -> C'}
    (h : A -> A') (k : B -> B') (l : C -> C')
    (p : k o f == f' o h) (q : l o g == g' o h)
    (u : B' -> Z) (v : C' -> Z) (r : forall a, u (f' a) = v (g' a))
    (a : A)
    : ap (Pushout_rec Z u v r o functor_pushout h k l p q) (pglue a)
      = ap u (p a) @ r (h a) @ (ap v (q a))^.
  Proof.
    refine (column_map_glue h k l p q (Pushout_rec Z u v r) a @ _).
    exact (concat2 (concat2 1 (Pushout_rec_beta_pglue Z u v r (h a))) 1).
  Defined.


  Local Definition direct_column_data {Z : Type} := normalized_bicocone H11 H13 H31 H33 Z.

  Local Definition decode_columns_left {Z : Type} (d : direct_column_data (Z:=Z))
      : Pushout f10 f30 -> Z
    := Pushout_rec Z (fst d.1.1) (snd d.1.1) d.1.2.

  Local Definition decode_columns_right {Z : Type} (d : direct_column_data (Z:=Z))
      : Pushout f14 f34 -> Z
    := Pushout_rec Z (fst d.2.1.1) (snd d.2.1.1) d.2.1.2.

  Local Definition decode_columns_glue {Z : Type} (d : direct_column_data (Z:=Z))
    : decode_columns_left d o left == decode_columns_right d o right.
  Proof.
    refine (pushout_homotopy_extend f12 f32 _ _ (d.2.2.1; d.2.2.2.1; _)).
    intro a.
    exact (transpose_boundary (change_boundary_ends
      (rec_glue f21 f01 f41 H11 H31 (fst d.1.1) (snd d.1.1) d.1.2 a)^
      (rec_glue f23 f03 f43 H13 H33 (fst d.2.1.1) (snd d.2.1.1) d.2.1.2 a)^
      (d.2.2.2.2 a))).
  Defined.

  Local Definition decode_direct_columns (Z : Type) :
    normalized_bicocone H11 H13 H31 H33 Z -> (Pushout left right -> Z)
    := fun d => Pushout_rec Z (decode_columns_left d) (decode_columns_right d)
         (decode_columns_glue d).

  Local Definition encode_direct_columns (Z : Type) :
    (Pushout left right -> Z) -> normalized_bicocone H11 H13 H31 H33 Z.
  Proof.
    intro u.
    pose (l := u o pushl).
    pose (r := u o pushr).
    pose (s := pushout_homotopy_restrict f12 f32 (l o left) (r o right)
      (fun a => ap u (pglue a))).
    snrefine ((((l o pushl, l o pushr); (fun a => ap l (pglue a)));
         ((r o pushl, r o pushr); (fun a => ap r (pglue a)));
         s.1; s.2.1; _)).
    intro a.
    exact (change_boundary_ends (column_map_glue f21 f01 f41 H11 H31 l a)
       (column_map_glue f23 f03 f43 H13 H33 r a) (transpose_boundary^-1 (s.2.2 a))).
  Defined.
End DirectThreeByThreeDecoder.
Section DirectThreeByThreeMaps.
  Context {A00 A02 A04 A20 A22 A24 A40 A42 A44 : Type}
    {f01 : A02 -> A00} {f03 : A02 -> A04}
    {f10 : A20 -> A00} {f12 : A22 -> A02} {f14 : A24 -> A04}
    {f21 : A22 -> A20} {f23 : A22 -> A24}
    {f30 : A20 -> A40} {f32 : A22 -> A42} {f34 : A24 -> A44}
    {f41 : A42 -> A40} {f43 : A42 -> A44}
    (H11 : f01 o f12 == f10 o f21) (H13 : f03 o f12 == f14 o f23)
    (H31 : f41 o f32 == f30 o f21) (H33 : f43 o f32 == f34 o f23).


  Let cols (Z : Type) := normalized_bicocone H11 H13 H31 H33 Z.
  Let rows (Z : Type) :=
    normalized_bicocone (fun a => (H11 a)^) (fun a => (H31 a)^)
      (fun a => (H13 a)^) (fun a => (H33 a)^) Z.

  Local Definition transpose_direct_bicocone (Z : Type) : cols Z -> rows Z.
  Proof.
    intros [[[m00 m40] l] [[[m04 m44] r] [t [b s]]]].
    snrefine (((m00,m04); t); ((m40,m44); b); l; r; _).
    intro a.
    exact (bc_source_transpose m00 m04 m40 m44
      (H11 a) (H13 a) (H31 a) (H33 a)
      (l (f21 a)) (r (f23 a)) (t (f12 a)) (b (f32 a)) (s a)).
  Defined.

  Local Definition transpose_direct_bicocone_inv (Z : Type) : rows Z -> cols Z.
  Proof.
    intros [[[m00 m04] t] [[[m40 m44] b] [l [r s]]]].
    snrefine (((m00,m40); l); ((m04,m44); r); t; b; _).
    intro a.
    exact ((bc_source_transpose m00 m04 m40 m44
      (H11 a) (H13 a) (H31 a) (H33 a)
      (l (f21 a)) (r (f23 a)) (t (f12 a)) (b (f32 a)))^-1 (s a)).
  Defined.

  Let left := functor_pushout f21 f01 f41 H11 H31.
  Let right := functor_pushout f23 f03 f43 H13 H33.
  Let top := functor_pushout f12 f10 f14
    (fun a => (H11 a)^) (fun a => (H13 a)^).
  Let bot := functor_pushout f32 f30 f34
    (fun a => (H31 a)^) (fun a => (H33 a)^).
  Let R := Pushout top bot.
  Let C := Pushout left right.

  Definition pushout_three_by_three_row_to_column : R -> C
    := decode_direct_columns (fun a => (H11 a)^) (fun a => (H31 a)^)
        (fun a => (H13 a)^) (fun a => (H33 a)^) C
      (transpose_direct_bicocone C (encode_direct_columns H11 H13 H31 H33 C idmap)).

  Definition pushout_three_by_three_column_to_row : C -> R
    := decode_direct_columns H11 H13 H31 H33 R
      (transpose_direct_bicocone_inv R (encode_direct_columns
        (fun a => (H11 a)^) (fun a => (H31 a)^)
        (fun a => (H13 a)^) (fun a => (H33 a)^) R idmap)).

  Lemma pushout_three_by_three_row_to_column_corner00 (a : A00)
    : pushout_three_by_three_row_to_column (pushl (pushl a)) = pushl (pushl a).
  Proof. reflexivity. Defined.

  Lemma pushout_three_by_three_column_to_row_corner00 (a : A00)
    : pushout_three_by_three_column_to_row (pushl (pushl a)) = pushl (pushl a).
  Proof. reflexivity. Defined.

  Lemma pushout_three_by_three_row_to_column_corner04 (a : A04)
    : pushout_three_by_three_row_to_column (pushl (pushr a)) = pushr (pushl a).
  Proof. reflexivity. Defined.

  Lemma pushout_three_by_three_column_to_row_corner04 (a : A04)
    : pushout_three_by_three_column_to_row (pushr (pushl a)) = pushl (pushr a).
  Proof. reflexivity. Defined.

  Lemma pushout_three_by_three_row_to_column_corner40 (a : A40)
    : pushout_three_by_three_row_to_column (pushr (pushl a)) = pushl (pushr a).
  Proof. reflexivity. Defined.

  Lemma pushout_three_by_three_column_to_row_corner40 (a : A40)
    : pushout_three_by_three_column_to_row (pushl (pushr a)) = pushr (pushl a).
  Proof. reflexivity. Defined.

  Lemma pushout_three_by_three_row_to_column_corner44 (a : A44)
    : pushout_three_by_three_row_to_column (pushr (pushr a)) = pushr (pushr a).
  Proof. reflexivity. Defined.

  Lemma pushout_three_by_three_column_to_row_corner44 (a : A44)
    : pushout_three_by_three_column_to_row (pushr (pushr a)) = pushr (pushr a).
  Proof. reflexivity. Defined.
End DirectThreeByThreeMaps.
