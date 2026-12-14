From HoTT Require Import Basics Types.Paths Colimits.Pushout Cubical.PathSquare.

Local Open Scope path_scope.

(** * 3-by-3 Lemma for pushouts *)

(* TODO: Write some intro text *)

(** ** Transposing and postcomposing a square with marked corners *)

Local Definition ap_split_target {A B Z W : Type}
  (l : A -> Z) (r : B -> Z) (k : Z -> W)
  {a a' : A} {b b' : B} (p : a = a') (q : b = b')
  (m : l a' = r b')
  : ap k (ap l p @ m @ (ap r q)^)
    = ap (k o l) p @ ap k m @ (ap (k o r) q)^.
Proof.
  destruct p, q.
  napply ap_pp_V.
Defined.

Section DoubleCoconeMarkedSquare.
  Context {X00 X04 X40 X44 Z : Type}
    (m00 : X00 -> Z) (m04 : X04 -> Z)
    (m40 : X40 -> Z) (m44 : X44 -> Z).
  Context {x00 y00 : X00} {x04 y04 : X04}
    {x40 y40 : X40} {x44 y44 : X44}
    (p00 : x00 = y00) (p04 : x04 = y04)
    (p40 : x40 = y40) (p44 : x44 = y44).
  Context (l : m00 y00 = m40 y40) (r : m04 y04 = m44 y44)
    (t : m00 x00 = m04 x04) (b : m40 x40 = m44 x44).

  Local Definition dc_source_transpose
    : PathSquare (ap m00 p00 @ l @ (ap m40 p40)^)
                 (ap m04 p04 @ r @ (ap m44 p44)^) t b
      <~> PathSquare (ap m00 p00^ @ t @ (ap m04 p04^)^)
                      (ap m40 p40^ @ b @ (ap m44 p44^)^) l r.
  Proof.
    destruct p00, p04, p40, p44.
    nrefine (_ oE sq_tr oE _^-1).
    all: napply sq_GGcc.
    all: napply concat_lr_1.
  Defined.

  Local Definition dc_source_postcompose {W : Type} (k : Z -> W)
    (s : PathSquare (ap m00 p00 @ l @ (ap m40 p40)^)
                    (ap m04 p04 @ r @ (ap m44 p44)^) t b)
    : PathSquare (ap (k o m00) p00 @ ap k l @ (ap (k o m40) p40)^)
                 (ap (k o m04) p04 @ ap k r @ (ap (k o m44) p44)^)
                 (ap k t) (ap k b).
  Proof.
    nrefine (sq_GGcc _ _ (sq_ap k s)).
    all: napply ap_split_target.
  Defined.
End DoubleCoconeMarkedSquare.

Local Lemma dc_source_transpose_postcompose
  {X00 X04 X40 X44 Z W : Type} (k : Z -> W)
  (m00 : X00 -> Z) (m04 : X04 -> Z)
  (m40 : X40 -> Z) (m44 : X44 -> Z)
  {x00 y00 : X00} {x04 y04 : X04}
  {x40 y40 : X40} {x44 y44 : X44}
  (p00 : x00 = y00) (p04 : x04 = y04)
  (p40 : x40 = y40) (p44 : x44 = y44)
  (l : m00 y00 = m40 y40) (r : m04 y04 = m44 y44)
  (t : m00 x00 = m04 x04) (b : m40 x40 = m44 x44)
  (s : PathSquare (ap m00 p00 @ l @ (ap m40 p40)^)
                  (ap m04 p04 @ r @ (ap m44 p44)^) t b)
  : dc_source_transpose (k o m00) (k o m04) (k o m40) (k o m44)
       p00 p04 p40 p44 (ap k l) (ap k r) (ap k t) (ap k b)
       (dc_source_postcompose m00 m04 m40 m44 p00 p04 p40 p44 l r t b k s)
    = dc_source_postcompose m00 m40 m04 m44 p00^ p40^ p04^ p44^ t b l r k
        (dc_source_transpose m00 m04 m40 m44 p00 p04 p40 p44 l r t b s).
Proof.
  destruct p00, p04, p40, p44.
  unfold dc_source_postcompose.
  cbn [dc_source_transpose ap_split_target ap inverse].
  revert s.
  equiv_intro (sq_GGcc (p0x:=t) (p1x:=b)
    (concat_lr_1 l) (concat_lr_1 r)) s.
  destruct_square s; reflexivity.
Defined.

(** ** Double cocones on a commutative 3-by-3 diagram *)

Section DoubleCocones.
  Context {A00 A02 A04 A20 A22 A24 A40 A42 A44 : Type}
    {f01 : A02 -> A00} {f03 : A02 -> A04}
    {f10 : A20 -> A00} {f12 : A22 -> A02} {f14 : A24 -> A04}
    {f21 : A22 -> A20} {f23 : A22 -> A24}
    {f30 : A20 -> A40} {f32 : A22 -> A42} {f34 : A24 -> A44}
    {f41 : A42 -> A40} {f43 : A42 -> A44}
    {H11 : f01 o f12 == f10 o f21} {H13 : f03 o f12 == f14 o f23}
    {H31 : f41 o f32 == f30 o f21} {H33 : f43 o f32 == f34 o f23}.

  Record DoubleCocone {Z : Type}
    {m00 : A00 -> Z} {m04 : A04 -> Z} {m40 : A40 -> Z} {m44 : A44 -> Z} := {
      dc_left : m00 o f10 == m40 o f30;
      dc_right : m04 o f14 == m44 o f34;
      dc_top : m00 o f01 == m04 o f03;
      dc_bottom : m40 o f41 == m44 o f43;
      dc_square : forall a : A22, PathSquare
        (ap m00 (H11 a) @ dc_left (f21 a) @ (ap m40 (H31 a))^)
        (ap m04 (H13 a) @ dc_right (f23 a) @ (ap m44 (H33 a))^)
        (dc_top (f12 a)) (dc_bottom (f32 a));
    }.

  Arguments DoubleCocone {Z} m00 m04 m40 m44.
  Arguments Build_DoubleCocone {Z m00 m04 m40 m44} & _ _ _ _ _.

  Definition postcompose_double_cocone {Z W : Type}
    {m00 : A00 -> Z} {m04 : A04 -> Z} {m40 : A40 -> Z} {m44 : A44 -> Z}
    (k : Z -> W) (d : DoubleCocone m00 m04 m40 m44)
    : DoubleCocone (k o m00) (k o m04) (k o m40) (k o m44).
  Proof.
    snapply Build_DoubleCocone.
    - exact (fun a => ap k (dc_left d a)).
    - exact (fun a => ap k (dc_right d a)).
    - exact (fun a => ap k (dc_top d a)).
    - exact (fun a => ap k (dc_bottom d a)).
    - intro a.
      napply (dc_source_postcompose m00 m04 m40 m44).
      exact (dc_square d a).
  Defined.

  (** *** Paths between double cocones with fixed corner maps *)

  Section DoubleCoconePaths.
    Context {Z : Type}
      {m00 : A00 -> Z} {m04 : A04 -> Z} {m40 : A40 -> Z} {m44 : A44 -> Z}.

    Local Abbreviation DoubleCoconeData :=
      (DoubleCocone m00 m04 m40 m44).

    Record DoubleCoconePath {d d' : DoubleCoconeData} := {
        dcp_left : dc_left d == dc_left d';
        dcp_right : dc_right d == dc_right d';
        dcp_top : dc_top d == dc_top d';
        dcp_bottom : dc_bottom d == dc_bottom d';
        dcp_square : forall a : A22,
          sq_GGGG (whiskerR (whiskerL _ (dcp_left (f21 a))) _)
            (whiskerR (whiskerL _ (dcp_right (f23 a))) _)
            (dcp_top (f12 a)) (dcp_bottom (f32 a)) (dc_square d a)
          = dc_square d' a;
      }.

    Arguments DoubleCoconePath d d' : clear implicits.
    Arguments Build_DoubleCoconePath {d d'} & _ _ _ _ _.

    Definition double_cocone_path_concat {d d' d'' : DoubleCoconeData}
      (e : DoubleCoconePath d d') (f : DoubleCoconePath d' d'')
      : DoubleCoconePath d d''.
    Proof.
      snapply Build_DoubleCoconePath.
      - exact (fun a => dcp_left e a @ dcp_left f a).
      - exact (fun a => dcp_right e a @ dcp_right f a).
      - exact (fun a => dcp_top e a @ dcp_top f a).
      - exact (fun a => dcp_bottom e a @ dcp_bottom f a).
      - intro a.
        rewrite !whiskerL_pp, !whiskerR_pp.
        lhs napply sq_GGGG_pp.
        rhs_V napply (dcp_square f a).
        exact (ap _ (dcp_square e a)).
    Defined.

    Definition double_cocone_path_inverse {d d' : DoubleCoconeData}
      (e : DoubleCoconePath d d') : DoubleCoconePath d' d.
    Proof.
      snapply Build_DoubleCoconePath.
      - exact (fun a => (dcp_left e a)^).
      - exact (fun a => (dcp_right e a)^).
      - exact (fun a => (dcp_top e a)^).
      - exact (fun a => (dcp_bottom e a)^).
      - intro a.
        rewrite !whiskerL_V, !whiskerR_V.
        lhs_V napply (ap _ (dcp_square e a)).
        napply sq_GGGG_pV.
    Defined.
  End DoubleCoconePaths.
End DoubleCocones.

Arguments DoubleCocone {A00 A02 A04 A20 A22 A24 A40 A42 A44}
  {f01 f03 f10 f12 f14 f21 f23 f30 f32 f34 f41 f43}
  H11 H13 H31 H33 {Z} m00 m04 m40 m44.
Arguments Build_DoubleCocone {A00 A02 A04 A20 A22 A24 A40 A42 A44}
  {f01 f03 f10 f12 f14 f21 f23 f30 f32 f34 f41 f43}
  {H11 H13 H31 H33 Z m00 m04 m40 m44} & _ _ _ _ _.

Arguments DoubleCoconePath {A00 A02 A04 A20 A22 A24 A40 A42 A44}
  {f01 f03 f10 f12 f14 f21 f23 f30 f32 f34 f41 f43}
  {H11 H13 H31 H33 Z m00 m04 m40 m44} d d'.
Arguments Build_DoubleCoconePath {A00 A02 A04 A20 A22 A24 A40 A42 A44}
  {f01 f03 f10 f12 f14 f21 f23 f30 f32 f34 f41 f43}
  {H11 H13 H31 H33 Z m00 m04 m40 m44 d d'} & _ _ _ _ _.

(** ** The action of a map of spans on the glue *)

Local Definition ap_split_glue {A B X Z : Type}
  (l : A -> X) (r : B -> X) {a a' : A} {b b' : B}
  (p : a = a') (q : b = b') (m : l a' = r b')
  (v : l a = r b) (beta : v = ap l p @ m @ (ap r q)^)
  (u : X -> Z)
  : ap u v = ap (u o l) p @ ap u m @ (ap (u o r) q)^.
Proof.
  lhs napply (ap _ beta).
  napply ap_split_target.
Defined.

Section SpanMapGlue.
  Local Definition column_map_glue
    {A B C A' B' C' Z : Type} {f : A -> B} {g : A -> C}
    {f' : A' -> B'} {g' : A' -> C'}
    (h : A -> A') (k : B -> B') (l : C -> C')
    (p : k o f == f' o h) (q : l o g == g' o h)
    (u : Pushout f' g' -> Z) (a : A)
    : ap (u o functor_pushout h k l p q) (pglue a)
      = ap (u o pushl) (p a) @ ap u (pglue (h a)) @ (ap (u o pushr) (q a))^.
  Proof.
    lhs napply (ap_compose (functor_pushout h k l p q)).
    napply (ap_split_glue pushl pushr).
    lhs napply functor_pushout_beta_pglue.
    napply whiskerL.
    napply ap_V.
  Defined.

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
    lhs napply (column_map_glue h k l p q).
    napply whiskerR.
    napply whiskerL.
    napply Pushout_rec_beta_pglue.
  Defined.

End SpanMapGlue.

(** ** Computing the central square of a double cocone *)

Local Lemma double_cocone_square_beta {Z : Type}
  {a00 a10 a01 a11 : Z}
  {lA lB lC : a00 = a10} {rA rB rC : a01 = a11}
  {t t' : a00 = a01} {b b' : a10 = a11}
  (n_l : lA = lB) (n_r : rA = rB) (c_l : lB = lC) (c_r : rB = rC)
  (c_t : t' = t) (c_b : b' = b)
  (s : PathSquare lC rC t b) (s' : PathSquare t' b' lA rA)
  (beta : sq_GGcc c_t c_b s'
     = sq_tr (sq_GGcc (n_l @ c_l)^ (n_r @ c_r)^ s))
  : sq_GGGG c_l c_r c_t c_b (sq_GGcc n_l n_r (sq_tr^-1 s')) = s.
Proof.
  destruct c_l, c_r, c_t, c_b, n_l, n_r.
  exact (moveR_equiv_V' sq_tr s' s beta).
Defined.

(** ** Postcomposition and the central square *)

Local Lemma ap_split_glue_postcompose {A B X Z W : Type}
  (l : A -> X) (r : B -> X) {a a' : A} {b b' : B}
  (p : a = a') (q : b = b') (m : l a' = r b')
  (v : l a = r b) (beta : v = ap l p @ m @ (ap r q)^)
  (u : X -> Z) (k : Z -> W)
  : ap_split_glue l r p q m v beta (k o u)
      @ (1 @@ ap_compose u k m @@ 1)
    = ap_compose u k v @ ap (ap k) (ap_split_glue l r p q m v beta u)
      @ ap_split_target (u o l) (u o r) k p q (ap u m).
Proof.
  destruct p, q.
  revert v beta; apply paths_ind_r.
  unfold ap_split_glue, ap_split_target.
  cbn [ap].
  destruct m; reflexivity.
Defined.

Local Lemma column_map_glue_postcompose
  {A B C A' B' C' Z W : Type} {f : A -> B} {g : A -> C}
  {f' : A' -> B'} {g' : A' -> C'}
  (h : A -> A') (k : B -> B') (l : C -> C')
  (p : k o f == f' o h) (q : l o g == g' o h)
  (u : Pushout f' g' -> Z) (m : Z -> W) (a : A)
  : column_map_glue h k l p q (m o u) a
      @ (1 @@ ap_compose u m (pglue (h a)) @@ 1)
    = ap_compose (u o functor_pushout h k l p q) m (pglue a)
      @ ap (ap m) (column_map_glue h k l p q u a)
      @ ap_split_target (u o pushl) (u o pushr) m
          (p a) (q a) (ap u (pglue (h a))).
Proof.
  unfold column_map_glue.
  lhs napply concat_pp_p.
  lhs napply whiskerL.
  1: napply (ap_split_glue_postcompose pushl pushr).
  lhs napply concat_p_pp.
  napply whiskerR.
  lhs napply concat_p_pp.
  rhs napply ap_p_pp.
  napply whiskerR.
  napply ap_compose_assoc.
Defined.

Local Lemma encoded_square_change {Z : Type} {a00 a10 a01 a11 : Z}
  {l l' l'' : a00 = a10} {r r' r'' : a01 = a11}
  {t t' : a00 = a01} {b b' : a10 = a11}
  (el : l = l') (er : r = r') (cl : l' = l'') (cr : r' = r'')
  (ct : t = t') (cb : b = b') (s : PathSquare t b l r)
  : sq_GGGG cl cr ct cb (sq_GGcc el er (sq_tr^-1 s))
    = sq_GGcc cl cr (sq_GGcc el er (sq_tr^-1 (sq_GGcc ct cb s))).
Proof.
  destruct el, er, cl, cr, ct, cb.
  reflexivity.
Defined.

(** ** Uniqueness of pushout recursion and comparison of squares *)

Local Lemma split_units {X Z : Type} (u : X -> Z) {x y : X} (p : x = y)
  : ap_split_glue idmap idmap 1 1 p p (1 @ concat_lr_1 p) u
    = concat_lr_1 (ap u p).
Proof.
  destruct p; reflexivity.
Defined.

Local Lemma adjust_side {Z : Type} {x y : Z} {p p' P q q' Q : x = y}
  (l : p = p') (r : q = q') (split_l : p' = P) (split_r : q' = Q)
  (e : P = Q) (s : PathSquare 1 1 p' q')
  (c : sq_1G^-1 s @ split_r = split_l @ e)
  : sq_ccGG l^ r^ s = sq_1G (l @ split_l @ e @ (r @ split_r)^).
Proof.
  destruct l, r, split_l, split_r, e.
  lhs_V napply (eisretr sq_1G s).
  napply ap.
  exact (equiv_p1_1q^-1 c).
Defined.

Section RecUnique.
  Context {A B C Z : Type} {f : A -> B} {g : A -> C}
    (u : Pushout f g -> Z)
    (s : forall a, u (pushl (f a)) = u (pushr (g a)))
    (e : forall a, s a = ap u (pglue a)).
  Let v := Pushout_rec Z (u o pushl) (u o pushr) s.
  Let beta := Pushout_rec_beta_pglue Z (u o pushl) (u o pushr) s.

  Local Definition pushout_rec_unique : v == u
    := Pushout_ind_FlFr v u (fun _ => 1) (fun _ => 1)
         (fun a => sq_tr^-1 (sq_1G (beta a @ e a))).

  Local Definition compare_ap {b : B} {c : C} (p : pushl b = pushr c)
    : ap v p = ap u p
    := sq_1G^-1 (ap_nat' pushout_rec_unique p).

  Local Lemma compare_ap_glue (a : A)
    : compare_ap (pglue a) = beta a @ e a.
  Proof.
    unfold compare_ap, pushout_rec_unique.
    rewrite ap_nat'_concat_Ap, Pushout_ind_FlFr_beta_pglue, eisretr.
    rapply (eissect sq_1G).
  Defined.

  Local Lemma compare_ap_split {b b' : B} {c c' : C}
    (p : b = b') (q : c = c') (m : pushl b' = pushr c')
    (w : pushl b = pushr c) (split : w = ap pushl p @ m @ (ap pushr q)^)
    : compare_ap w @ ap_split_glue pushl pushr p q m w split u
      = ap_split_glue pushl pushr p q m w split v @ (1 @@ compare_ap m @@ 1).
  Proof.
    destruct p, q.
    revert split; equiv_intro (equiv_concat_r (concat_lr_1 m) w) r.
    destruct r.
    lhs napply (whiskerL _ (split_units u w)).
    rhs napply (whiskerR (split_units v w) _).
    apply concat_lr_1_nat.
  Defined.

  Local Lemma rec_unique_side
    {A' B' C' : Type} {f' : A' -> B'} {g' : A' -> C'}
    (h : A' -> A) (k : B' -> B) (j : C' -> C)
    (p : k o f' == f o h) (q : j o g' == g o h) (a : A')
    : ap_nat' (pushout_rec_unique o functor_pushout h k j p q)
        (pglue a)
      = sq_1G (rec_glue h k j p q (u o pushl) (u o pushr) s a
          @ (1 @@ e (h a) @@ 1) @ (column_map_glue h k j p q u a)^).
  Proof.
    lhs napply (ap_nat'_precompose pushout_rec_unique).
    unfold rec_glue.
    rhs napply (ap sq_1G (whiskerR (concat_pp_p _ _ _) _)).
    napply adjust_side.
    lhs napply compare_ap_split.
    napply whiskerL.
    rhs_V napply whiskerR_pp.
    napply (ap (fun z => z @@ 1)).
    rhs_V napply whiskerL_pp.
    napply ap.
    napply compare_ap_glue.
  Defined.
End RecUnique.

Local Lemma paste_comparison {Z : Type} {a b c d : Z}
  {l l' L L' : a = c} {r r' R R' : b = d}
  {t t' : a = b} {u u' : c = d}
  (rec_l : l = L) (rec_r : r = R) (map_l : l' = L') (map_r : r' = R')
  (cl : L = L') (cr : R = R') (ct : t = t') (cu : u = u')
  (s : PathSquare L R t u) (h : PathSquare t' u' l' r')
  (compare : sq_GGGG cl cr ct cu s = sq_GGcc map_l map_r (sq_tr^-1 h))
  : sq_GGcc (ct @ concat_lr_1 t') (cu @ concat_lr_1 u')
      (sq_tr (sq_GGcc rec_l^ rec_r^ s))
    = sq_concat_v (sq_concat_v (sq_1G (rec_l @ cl @ map_l^)) h)
        (sq_flip_v (sq_1G (rec_r @ cr @ map_r^))).
Proof.
  destruct cl, cr, ct, cu.
  revert s compare; apply paths_ind_r.
  destruct map_l, map_r, rec_l, rec_r.
  destruct_square h; reflexivity.
Defined.

(** ** Maps out of the pushout of the columns *)

Section Columns.
  Context {A00 A02 A04 A20 A22 A24 A40 A42 A44 : Type}
    {f01 : A02 -> A00} {f03 : A02 -> A04}
    {f10 : A20 -> A00} {f12 : A22 -> A02} {f14 : A24 -> A04}
    {f21 : A22 -> A20} {f23 : A22 -> A24}
    {f30 : A20 -> A40} {f32 : A22 -> A42} {f34 : A24 -> A44}
    {f41 : A42 -> A40} {f43 : A42 -> A44}
    {H11 : f01 o f12 == f10 o f21} {H13 : f03 o f12 == f14 o f23}
    {H31 : f41 o f32 == f30 o f21} {H33 : f43 o f32 == f34 o f23}.

  Let left := functor_pushout f21 f01 f41 H11 H31.
  Let right := functor_pushout f23 f03 f43 H13 H33.

  (** *** Recursion from a double cocone and restriction to the diagram *)

  Section DoubleCoconeRec.
    Context {Z : Type} {m00 : A00 -> Z} {m04 : A04 -> Z}
      {m40 : A40 -> Z} {m44 : A44 -> Z}
      (d : DoubleCocone H11 H13 H31 H33 m00 m04 m40 m44).

    Local Definition double_cocone_rec_left : Pushout f10 f30 -> Z
      := Pushout_rec Z m00 m40 (dc_left d).

    Local Definition double_cocone_rec_right : Pushout f14 f34 -> Z
      := Pushout_rec Z m04 m44 (dc_right d).

    Local Definition double_cocone_rec_glue
      : double_cocone_rec_left o left == double_cocone_rec_right o right.
    Proof.
      snapply Pushout_ind_FlFr.
      1: exact (dc_top d).
      1: exact (dc_bottom d).
      intro a.
      nrefine (sq_GGcc _ _ (dc_square d a)).
      all: symmetry; napply rec_glue.
    Defined.

    Definition double_cocone_rec : Pushout left right -> Z
      := Pushout_rec Z double_cocone_rec_left double_cocone_rec_right
           double_cocone_rec_glue.
  End DoubleCoconeRec.

  Definition double_cocone_of_glue {Z : Type}
    (l : Pushout f10 f30 -> Z) (r : Pushout f14 f34 -> Z)
    (glue : l o left == r o right)
    : DoubleCocone H11 H13 H31 H33
        (l o pushl) (r o pushl) (l o pushr) (r o pushr).
  Proof.
    snrefine (Build_DoubleCocone
      (fun a => ap l (pglue a)) (fun a => ap r (pglue a))
      (glue o pushl) (glue o pushr) _).
    intro a.
    refine (sq_GGcc _ _ (sq_tr^-1 (ap_nat' glue (pglue a)))).
    all: napply column_map_glue.
  Defined.

  Definition double_cocone_of_map {Z : Type} (u : Pushout left right -> Z)
    := double_cocone_of_glue (u o pushl) (u o pushr)
         (fun a => ap u (pglue a)).

  Lemma double_cocone_of_map_idmap
    : DoubleCoconePath (double_cocone_of_map idmap)
        (double_cocone_of_glue pushl pushr pglue).
  Proof.
    pose (e := fun a => ap_idmap (pglue' left right a)).
    snrefine (Build_DoubleCoconePath (fun _ => 1) (fun _ => 1)
      (e o pushl) (e o pushr) _).
    intro a.
    cbn [double_cocone_of_map double_cocone_of_glue dc_square].
    lhs napply encoded_square_change.
    rewrite (sq_GGcc_ap_nat' e (pglue a)).
    reflexivity.
  Defined.

  (** *** The computation rule for double cocone recursion *)

  Definition double_cocone_rec_beta {Z : Type}
    {m00 : A00 -> Z} {m04 : A04 -> Z} {m40 : A40 -> Z} {m44 : A44 -> Z}
    (d : DoubleCocone H11 H13 H31 H33 m00 m04 m40 m44)
    : DoubleCoconePath (double_cocone_of_map (double_cocone_rec d)) d.
  Proof.
    snapply Build_DoubleCoconePath.
    1,2: napply Pushout_rec_beta_pglue.
    1,2: intro a; napply (Pushout_rec_beta_pglue (f:=left) (g:=right)).
    intro a.
    cbn [double_cocone_of_map double_cocone_of_glue dc_square].
    napply double_cocone_square_beta.
    lhs napply (sq_GGcc_ap_nat' _ (pglue a)).
    unfold double_cocone_rec_glue.
    rewrite ap_nat'_concat_Ap, Pushout_ind_FlFr_beta_pglue.
    reflexivity.
  Defined.

  (** *** Restriction commutes with postcomposition *)

  Lemma double_cocone_of_glue_postcompose {Z W : Type} (k : Z -> W)
    {l : Pushout f10 f30 -> Z} {r : Pushout f14 f34 -> Z}
    {glue : l o left == r o right} {glue' : k o l o left == k o r o right}
    (compare_glue : glue' == fun a => ap k (glue a))
    : DoubleCoconePath (double_cocone_of_glue (k o l) (k o r) glue')
        (postcompose_double_cocone k (double_cocone_of_glue l r glue)).
  Proof.
    snapply Build_DoubleCoconePath.
    1,2: intro a; napply ap_compose.
    1: exact (compare_glue o pushl).
    1: exact (compare_glue o pushr).
    intro a.
    cbn [double_cocone_of_glue dc_square postcompose_double_cocone].
    rewrite encoded_square_change.
    rewrite (sq_GGcc_ap_nat' compare_glue (pglue a)).
    rewrite ap_nat'_postcompose.
    lhs_V napply sq_GGGG_pp.
    rewrite !column_map_glue_postcompose.
    napply sq_GGcc_tr_ap.
  Defined.

  (** *** Comparing a decoded double cocone with a given map *)

  Section Comparison.
    Context {Z : Type} (u : Pushout left right -> Z).
    Let ul := u o pushl.
    Let ur := u o pushr.
    Let glue (a : Pushout f12 f32) := ap u (pglue a).
    Context {d : DoubleCocone H11 H13 H31 H33
                   (ul o pushl) (ur o pushl) (ul o pushr) (ur o pushr)}
      (comparison : DoubleCoconePath (double_cocone_of_map u) d).
    Let e := double_cocone_path_inverse comparison.

    Local Definition hl := pushout_rec_unique ul (dc_left d) (dcp_left e).
    Local Definition hr := pushout_rec_unique ur (dc_right d) (dcp_right e).

    Local Definition decoded_glue := double_cocone_rec_glue d.

    Local Definition conjugated_glue (x : Pushout f12 f32)
      : double_cocone_rec_left d (left x)
        = double_cocone_rec_right d (right x)
      := hl (left x) @ glue x @ (hr (right x))^.

    Local Definition top (a : A02)
      : decoded_glue (pushl a) = conjugated_glue (pushl a)
      := dcp_top e a @ concat_lr_1 (glue (pushl a)).

    Local Definition bot (a : A42)
      : decoded_glue (pushr a) = conjugated_glue (pushr a)
      := dcp_bottom e a @ concat_lr_1 (glue (pushr a)).

    Local Lemma compare_center (a : A22)
      : sq_GGcc (top (f12 a)) (bot (f32 a))
          (ap_nat' decoded_glue (pglue a))
        = ap_nat' conjugated_glue (pglue a).
    Proof.
      unfold decoded_glue, double_cocone_rec_glue, conjugated_glue.
      rewrite ap_nat'_concat_Ap, Pushout_ind_FlFr_beta_pglue.
      rewrite !ap_nat'_pp, ap_nat'_V.
      rewrite !rec_unique_side.
      napply paste_comparison.
      exact (dcp_square e a).
    Defined.

    Definition moveR_double_cocone_rec : double_cocone_rec d == u.
    Proof.
      snapply Pushout_ind_FlFr.
      1: exact hl.
      1: exact hr.
      intro a.
      napply moveR_pM.
      lhs napply (Pushout_rec_beta_pglue (f:=left) (g:=right)).
      napply (Pushout_ind2paths decoded_glue conjugated_glue).
      exact compare_center.
    Defined.
  End Comparison.

End Columns.

(** ** Transposing the diagram *)

Section TransposeDoubleCocones.
  Context {A00 A02 A04 A20 A22 A24 A40 A42 A44 : Type}
    {f01 : A02 -> A00} {f03 : A02 -> A04}
    {f10 : A20 -> A00} {f12 : A22 -> A02} {f14 : A24 -> A04}
    {f21 : A22 -> A20} {f23 : A22 -> A24}
    {f30 : A20 -> A40} {f32 : A22 -> A42} {f34 : A24 -> A44}
    {f41 : A42 -> A40} {f43 : A42 -> A44}
    {H11 : f01 o f12 == f10 o f21} {H13 : f03 o f12 == f14 o f23}
    {H31 : f41 o f32 == f30 o f21} {H33 : f43 o f32 == f34 o f23}.

  Context {Z : Type}
    {m00 : A00 -> Z} {m04 : A04 -> Z} {m40 : A40 -> Z} {m44 : A44 -> Z}.

  Let column_data := DoubleCocone H11 H13 H31 H33 m00 m04 m40 m44.
  Let row_data := DoubleCocone
    (fun a => (H11 a)^) (fun a => (H31 a)^)
    (fun a => (H13 a)^) (fun a => (H33 a)^) m00 m40 m04 m44.

  Local Abbreviation transpose_square a :=
    (dc_source_transpose m00 m04 m40 m44
       (H11 a) (H13 a) (H31 a) (H33 a) _ _ _ _).

  Definition transpose_double_cocone (d : column_data) : row_data
    := Build_DoubleCocone (dc_top d) (dc_bottom d) (dc_left d) (dc_right d)
         (fun a => transpose_square a (dc_square d a)).

  Definition transpose_double_cocone_inv (d : row_data) : column_data
    := Build_DoubleCocone (dc_top d) (dc_bottom d) (dc_left d) (dc_right d)
         (fun a => (transpose_square a)^-1 (dc_square d a)).

  Local Lemma transpose_square_change (a : A22)
    {l l' : m00 (f10 (f21 a)) = m40 (f30 (f21 a))}
    {r r' : m04 (f14 (f23 a)) = m44 (f34 (f23 a))}
    {t t' : m00 (f01 (f12 a)) = m04 (f03 (f12 a))}
    {b b' : m40 (f41 (f32 a)) = m44 (f43 (f32 a))}
    (el : l = l') (er : r = r') (et : t = t') (eb : b = b')
    (s : PathSquare (ap m00 (H11 a) @ l @ (ap m40 (H31 a))^)
           (ap m04 (H13 a) @ r @ (ap m44 (H33 a))^) t b)
    : sq_GGGG (concat2 (concat2 1 et) 1) (concat2 (concat2 1 eb) 1) el er
        (transpose_square a s)
      = transpose_square a
          (sq_GGGG (concat2 (concat2 1 el) 1) (concat2 (concat2 1 er) 1)
             et eb s).
  Proof.
    destruct el, er, et, eb; reflexivity.
  Defined.
End TransposeDoubleCocones.

(** ** Postcomposition and transposition *)

Section RowComparisons.
  Context {A00 A02 A04 A20 A22 A24 A40 A42 A44 : Type}
    {f01 : A02 -> A00} {f03 : A02 -> A04}
    {f10 : A20 -> A00} {f12 : A22 -> A02} {f14 : A24 -> A04}
    {f21 : A22 -> A20} {f23 : A22 -> A24}
    {f30 : A20 -> A40} {f32 : A22 -> A42} {f34 : A24 -> A44}
    {f41 : A42 -> A40} {f43 : A42 -> A44}
    {H11 : f01 o f12 == f10 o f21} {H13 : f03 o f12 == f14 o f23}
    {H31 : f41 o f32 == f30 o f21} {H33 : f43 o f32 == f34 o f23}.

  Context {Z : Type}
    {m00 : A00 -> Z} {m04 : A04 -> Z} {m40 : A40 -> Z} {m44 : A44 -> Z}.
  Let column_data := DoubleCocone H11 H13 H31 H33 m00 m04 m40 m44.

  Context {W : Type} (k : Z -> W).

  Local Lemma postcompose_square_change (a : A22)
    {l l' : m00 (f10 (f21 a)) = m40 (f30 (f21 a))}
    {r r' : m04 (f14 (f23 a)) = m44 (f34 (f23 a))}
    {t t' : m00 (f01 (f12 a)) = m04 (f03 (f12 a))}
    {b b' : m40 (f41 (f32 a)) = m44 (f43 (f32 a))}
    (el : l = l') (er : r = r') (et : t = t') (eb : b = b')
    (s : PathSquare (ap m00 (H11 a) @ l @ (ap m40 (H31 a))^)
           (ap m04 (H13 a) @ r @ (ap m44 (H33 a))^) t b)
    : sq_GGGG (concat2 (concat2 1 (ap (ap k) el)) 1)
        (concat2 (concat2 1 (ap (ap k) er)) 1)
        (ap (ap k) et) (ap (ap k) eb)
        (dc_source_postcompose m00 m04 m40 m44
          (H11 a) (H13 a) (H31 a) (H33 a) l r t b k s)
      = dc_source_postcompose m00 m04 m40 m44
          (H11 a) (H13 a) (H31 a) (H33 a) l' r' t' b' k
          (sq_GGGG (concat2 (concat2 1 el) 1) (concat2 (concat2 1 er) 1)
             et eb s).
  Proof.
    destruct el, er, et, eb; reflexivity.
  Defined.

  Definition postcompose_double_cocone_path {d d' : column_data}
    (e : DoubleCoconePath d d')
    : DoubleCoconePath (postcompose_double_cocone k d)
        (postcompose_double_cocone k d').
  Proof.
    snapply Build_DoubleCoconePath.
    - exact (fun a => ap (ap k) (dcp_left e a)).
    - exact (fun a => ap (ap k) (dcp_right e a)).
    - exact (fun a => ap (ap k) (dcp_top e a)).
    - exact (fun a => ap (ap k) (dcp_bottom e a)).
    - intro a.
      lhs napply (postcompose_square_change a).
      exact (ap _ (dcp_square e a)).
  Defined.

  Local Abbreviation row_data :=
    (DoubleCocone (fun a => (H11 a)^) (fun a => (H31 a)^)
       (fun a => (H13 a)^) (fun a => (H33 a)^)).

  Local Definition moveR_postcompose_transpose (d : column_data)
    {r : row_data (k o m00) (k o m40) (k o m04) (k o m44)}
    (e : DoubleCoconePath (postcompose_double_cocone k d)
           (transpose_double_cocone_inv r))
    : DoubleCoconePath
        (postcompose_double_cocone k (transpose_double_cocone d)) r.
  Proof.
    destruct e as [el er et eb central].
    snrefine (Build_DoubleCoconePath et eb el er _).
    intro a.
    lhs_V napply ap.
    1: napply dc_source_transpose_postcompose.
    lhs napply (transpose_square_change
      (H11:=H11) (H13:=H13) (H31:=H31) (H33:=H33) a).
    napply moveR_equiv_M'.
    exact (central a).
  Defined.

  Local Definition moveR_postcompose_transpose_inv
    (r : row_data m00 m40 m04 m44)
    {d : DoubleCocone H11 H13 H31 H33
           (k o m00) (k o m04) (k o m40) (k o m44)}
    (e : DoubleCoconePath (postcompose_double_cocone k r)
           (transpose_double_cocone d))
    : DoubleCoconePath
        (postcompose_double_cocone k (transpose_double_cocone_inv r)) d.
  Proof.
    destruct e as [et eb el er central].
    snrefine (Build_DoubleCoconePath el er et eb _).
    intro a.
    rapply (equiv_inj (equiv_fun _)).
    lhs_V napply (transpose_square_change
      (H11:=H11) (H13:=H13) (H31:=H31) (H33:=H33) a).
    rhs_V exact (central a).
    napply ap.
    lhs napply dc_source_transpose_postcompose.
    napply ap.
    napply eisretr.
  Defined.

End RowComparisons.

(** ** Comparing a composite with the identity *)

Section Composite.
  Context {A00 A02 A04 A20 A22 A24 A40 A42 A44 : Type}
    {f01 : A02 -> A00} {f03 : A02 -> A04}
    {f10 : A20 -> A00} {f12 : A22 -> A02} {f14 : A24 -> A04}
    {f21 : A22 -> A20} {f23 : A22 -> A24}
    {f30 : A20 -> A40} {f32 : A22 -> A42} {f34 : A24 -> A44}
    {f41 : A42 -> A40} {f43 : A42 -> A44}
    {H11 : f01 o f12 == f10 o f21} {H13 : f03 o f12 == f14 o f23}
    {H31 : f41 o f32 == f30 o f21} {H33 : f43 o f32 == f34 o f23}
    {K11 : f10 o f21 == f01 o f12} {K13 : f30 o f21 == f41 o f32}
    {K31 : f14 o f23 == f03 o f12} {K33 : f34 o f23 == f43 o f32}.

  Let left := functor_pushout f21 f01 f41 H11 H31.
  Let right := functor_pushout f23 f03 f43 H13 H33.
  Let top := functor_pushout f12 f10 f14 K11 K31.
  Let bottom := functor_pushout f32 f30 f34 K13 K33.
  Let columns := double_cocone_of_glue (pushl' left right) pushr pglue.
  Let rows := double_cocone_of_glue (pushl' top bottom) pushr pglue.

  Context
    (d : DoubleCocone H11 H13 H31 H33
      (pushl' top bottom o pushl) (pushl' top bottom o pushr)
      (pushr' top bottom o pushl) (pushr' top bottom o pushr))
    (r : DoubleCocone K11 K13 K31 K33
      (pushl' left right o pushl) (pushl' left right o pushr)
      (pushr' left right o pushl) (pushr' left right o pushr)).
  Let h : Pushout left right -> Pushout top bottom := double_cocone_rec d.
  Let k : Pushout top bottom -> Pushout left right := double_cocone_rec r.

  Local Definition sect_double_cocone_rec
    (move : DoubleCoconePath (postcompose_double_cocone k rows) r
         -> DoubleCoconePath (postcompose_double_cocone k d) columns)
    : k o h == idmap.
  Proof.
    intro c.
    rhs_V napply (moveR_double_cocone_rec idmap double_cocone_of_map_idmap).
    symmetry.
    napply (moveR_double_cocone_rec (k o h)).
    napply double_cocone_path_concat.
    - napply double_cocone_path_concat.
      + napply double_cocone_of_glue_postcompose.
        exact (fun a => ap_compose h k (pglue a)).
      + napply postcompose_double_cocone_path.
        exact (double_cocone_rec_beta d).
    - napply move.
      napply double_cocone_path_concat.
      + napply double_cocone_path_inverse.
        napply double_cocone_of_glue_postcompose.
        exact (fun _ => 1).
      + exact (double_cocone_rec_beta r).
  Defined.
End Composite.

(** ** The 3-by-3 lemma for pushouts

TODO Ali Write
<<
    A00 <--f01-- A02 --f03--> A04
     ^            ^            ^
 f10 |    H11     | f12  H13   | f14
     |            |            |
    A20 <--f21-- A22 --f23--> A24
     |            |            |
 f30 |    H31     | f32  H33   | f34
     v            v            v
    A40 <--f41-- A42 --f43--> A44
>>
*)
Definition equiv_pushout_three_by_three
  {A00 A02 A04 A20 A22 A24 A40 A42 A44 : Type}
  {f01 : A02 -> A00} {f03 : A02 -> A04}
  {f10 : A20 -> A00} {f12 : A22 -> A02} {f14 : A24 -> A04}
  {f21 : A22 -> A20} {f23 : A22 -> A24}
  {f30 : A20 -> A40} {f32 : A22 -> A42} {f34 : A24 -> A44}
  {f41 : A42 -> A40} {f43 : A42 -> A44}
  (H11 : f01 o f12 == f10 o f21) (H13 : f03 o f12 == f14 o f23)
  (H31 : f41 o f32 == f30 o f21) (H33 : f43 o f32 == f34 o f23)
  : Pushout
      (functor_pushout f12 f10 f14 (fun a => (H11 a)^) (fun a => (H13 a)^))
      (functor_pushout f32 f30 f34 (fun a => (H31 a)^) (fun a => (H33 a)^))
    <~> Pushout
      (functor_pushout f21 f01 f41 H11 H31)
      (functor_pushout f23 f03 f43 H13 H33).
Proof.
  set (R := Pushout _ _); set (C := Pushout _ _).
  snapply equiv_adjointify.
  - napply double_cocone_rec.
    napply transpose_double_cocone.
    snapply double_cocone_of_glue.
    + exact pushl.
    + exact pushr.
    + exact pglue.
  - napply double_cocone_rec.
    napply transpose_double_cocone_inv.
    snapply double_cocone_of_glue.
    + exact pushl.
    + exact pushr.
    + exact pglue.
  - napply sect_double_cocone_rec.
    napply moveR_postcompose_transpose_inv.
  - napply sect_double_cocone_rec.
    napply moveR_postcompose_transpose.
Defined.
