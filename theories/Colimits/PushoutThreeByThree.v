From HoTT Require Import Basics Types.Arrow Types.Forall Types.Paths
  Types.Bool Types.Prod Types.Sigma Colimits.Pushout WildCat.Paths WildCat.Square.

(** The two iterated pushouts of a commutative 3-by-3 diagram agree.
    A map out is encoded by four corner maps, four edge homotopies, and
    one WildCat square. The marked data form a pointwise relation; applying
    its transpose and inverse gives both directions without funext. *)
Module PushoutThreeByThreeProof.
Module PathSquareOrdinary.
Local Existing Instances isgraph_paths is2graph_paths | 10.
Local Open Scope path_scope.

(** Scratch notation for the top/bottom/left/right order used in the
    checked direct proof. The type is the existing WildCat square. *)
Definition PathSquare {A : Type} {a00 a10 a01 a11 : A}
  (px0 : a00 = a10) (px1 : a01 = a11) (p0x : a00 = a01) (p1x : a10 = a11)
  := Square p0x p1x px0 px1.

Definition sq_id {A : Type} {x : A} : PathSquare (idpath x) 1 1 1 := 1.

Definition sq_path {A : Type} {a00 a10 a01 a11 : A}
  {px0 : a00 = a10} {px1 : a01 = a11} {p0x : a00 = a01} {p1x : a10 = a11}
  : (px0 @ p1x = p0x @ px1) <~> PathSquare px0 px1 p0x p1x := equiv_idmap.

Definition sq_G1 {A : Type} {x y : A} {p p' : x = y}
  : (p = p') <~> PathSquare p p' 1 1 := equiv_p1_1q.

Definition sq_1G {A : Type} {x y : A} {q q' : x = y}
  : (q = q') <~> PathSquare 1 1 q q'
  := equiv_1p_q1 oE equiv_path_inverse _ _.

Definition sq_refl_h {A : Type} {x y : A} (p : x = y)
  : PathSquare p p 1 1 := sq_G1 1.

Definition sq_refl_v {A : Type} {x y : A} (p : x = y)
  : PathSquare 1 1 p p := sq_1G 1.

Definition sq_tr {A : Type} {a00 a10 a01 a11 : A}
  {px0 : a00 = a10} {px1 : a01 = a11} {p0x : a00 = a01} {p1x : a10 = a11}
  : PathSquare px0 px1 p0x p1x <~> PathSquare p0x p1x px0 px1
  := equiv_path_inverse _ _.

Definition sq_flip_v {A : Type} {a00 a10 a01 a11 : A}
  {px0 : a00 = a10} {px1 : a01 = a11} {p0x : a00 = a01} {p1x : a10 = a11}
  : PathSquare px0 px1 p0x p1x <~> PathSquare px0^ px1^ p1x p0x.
Proof.
  destruct px0, px1.
  exact (sq_1G oE equiv_path_inverse _ _ oE sq_1G^-1).
Defined.

Section EdgeChanges.
  Context {A : Type} {a00 a10 a01 a11 : A}
    {px0 : a00 = a10} {px1 : a01 = a11} {p0x : a00 = a01} {p1x : a10 = a11}.

  Definition sq_GGGG {px0' px1' p0x' p1x'}
    (p : px0 = px0') (q : px1 = px1') (r : p0x = p0x') (s : p1x = p1x')
    : PathSquare px0 px1 p0x p1x <~> PathSquare px0' px1' p0x' p1x'.
  Proof. destruct p, q, r, s; exact equiv_idmap. Defined.

  Definition sq_GGcc {px0' px1'} (p : px0 = px0') (q : px1 = px1')
    := sq_GGGG p q 1 1.
  Definition sq_ccGG {p0x' p1x'} (r : p0x = p0x') (s : p1x = p1x')
    := sq_GGGG 1 1 r s.
  Definition sq_ccGc {p0x'} (r : p0x = p0x')
    := sq_GGGG 1 1 r 1.
End EdgeChanges.

Definition sq_concat_h {A : Type} {a00 a10 a01 a11 a02 a12 : A}
  {px0 : a00 = a10} {px1 : a01 = a11} {p0x : a00 = a01} {p1x : a10 = a11}
  {p0y : a01 = a02} {p1y : a11 = a12} {px2 : a02 = a12}
  (s : PathSquare px0 px1 p0x p1x) (t : PathSquare px1 px2 p0y p1y)
  : PathSquare px0 px2 (p0x @ p0y) (p1x @ p1y) := vconcat (A:=A) s t.

Definition sq_concat_v {A : Type} {a00 a10 a01 a11 a20 a21 : A}
  {px0 : a00 = a10} {px1 : a01 = a11} {p0x : a00 = a01} {p1x : a10 = a11}
  {py0 : a10 = a20} {py1 : a11 = a21} {p2x : a20 = a21}
  (s : PathSquare px0 px1 p0x p1x) (t : PathSquare py0 py1 p1x p2x)
  : PathSquare (px0 @ py0) (px1 @ py1) p0x p2x := hconcat (A:=A) s t.

Definition sq_ap {A B : Type} (f : A -> B) {a00 a10 a01 a11 : A}
  {px0 : a00 = a10} {px1 : a01 = a11} {p0x : a00 = a01} {p1x : a10 = a11}
  (s : PathSquare px0 px1 p0x p1x)
  : PathSquare (ap f px0) (ap f px1) (ap f p0x) (ap f p1x)
  := (ap_pp f px0 p1x)^ @ ap (ap f) s @ ap_pp f p0x px1.

Lemma sq_ap_refl_h {A B : Type} (f : A -> B) {x y : A} (p : x = y)
  : sq_ap f (sq_refl_h p) = sq_refl_h (ap f p).
Proof. destruct p; reflexivity. Defined.
End PathSquareOrdinary.

Module DirectNoFunext.
Import PathSquareOrdinary.

Local Open Scope path_scope.

Section Homotopy.

  Section PushoutHomotopy.
    Context {A B C Z : Type} (f : A -> B) (g : A -> C)
      (u v : Pushout f g -> Z).

    Definition PushoutHomotopyData :=
      { l : forall b : B, u (pushl b) = v (pushl b) &
      { r : forall c : C, u (pushr c) = v (pushr c) &
      forall a : A, PathSquare (l (f a)) (r (g a))
        (ap u (pglue a)) (ap v (pglue a)) } }.

  End PushoutHomotopy.

  Local Definition equiv_homotopy_pathover {X Z : Type} {u v : X -> Z}
    {x y : X} (p : x = y) (l : u x = v x) (r : u y = v y)
    : (transport (fun z => u z = v z) p l = r)
      <~> PathSquare l r (ap u p) (ap v p).
  Proof.
    destruct p.
    exact (sq_path oE equiv_p1_1q).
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

End Homotopy.

Definition equiv_bicocone_square_transpose {Z : Type}
  {a00 a04 a40 a44 b00 b04 b40 b44 : Z}
  (H00 : a00 = b00) (H04 : a04 = b04)
  (H40 : a40 = b40) (H44 : a44 = b44)
  (l : b00 = b40) (r : b04 = b44)
  (t : a00 = a04) (b : a40 = a44)
  : PathSquare ((H00 @ l) @ H40^) ((H04 @ r) @ H44^) t b
    <~> PathSquare ((H00^ @ t) @ H04) ((H40^ @ b) @ H44) l r.
Proof.
  destruct H00, H04, H40, H44.
  refine (sq_GGcc ((concat_p1 (1 @ t) @ concat_1p t)^)
                  ((concat_p1 (1 @ b) @ concat_1p b)^) oE sq_tr oE _).
  exact (sq_GGcc (concat_p1 (1 @ l) @ concat_1p l)
                (concat_p1 (1 @ r) @ concat_1p r)).
Defined.

Local Definition ap_bc_left {Z W : Type} (k : Z -> W)
  {a0 a1 a2 a3 : Z} (p : a0 = a1) (q : a1 = a2) (r : a3 = a2)
  : ap k (p @ q @ r^) = ap k p @ ap k q @ (ap k r)^.
Proof. destruct r, q, p; reflexivity. Defined.

Section BicoconeMarkedSquare.
  Context {X00 X04 X40 X44 Z : Type}
    (m00 : X00 -> Z) (m04 : X04 -> Z)
    (m40 : X40 -> Z) (m44 : X44 -> Z).
  Context {x00 y00 : X00} {x04 y04 : X04}
    {x40 y40 : X40} {x44 y44 : X44}
    (p00 : x00 = y00) (p04 : x04 = y04)
    (p40 : x40 = y40) (p44 : x44 = y44).
  Context (l : m00 y00 = m40 y40) (r : m04 y04 = m44 y44)
    (t : m00 x00 = m04 x04) (b : m40 x40 = m44 x44).

  Local Definition bc_source_transpose
    : PathSquare (ap m00 p00 @ l @ (ap m40 p40)^)
                 (ap m04 p04 @ r @ (ap m44 p44)^) t b
      <~> PathSquare (ap m00 p00^ @ t @ (ap m04 p04^)^)
                      (ap m40 p40^ @ b @ (ap m44 p44^)^) l r.
  Proof.
    destruct p00, p04, p40, p44.
    exact (equiv_bicocone_square_transpose 1 1 1 1 l r t b).
  Defined.

  Local Definition bc_source_postcompose {W : Type} (k : Z -> W)
    (s : PathSquare (ap m00 p00 @ l @ (ap m40 p40)^)
                    (ap m04 p04 @ r @ (ap m44 p44)^) t b)
    : PathSquare (ap (k o m00) p00 @ ap k l @ (ap (k o m40) p40)^)
                 (ap (k o m04) p04 @ ap k r @ (ap (k o m44) p44)^)
                 (ap k t) (ap k b).
  Proof.
    refine (sq_GGcc _ _ (sq_ap k s)).
    - exact (ap_bc_left k (ap m00 p00) l (ap m40 p40)
       @ concat2 (concat2 (ap_compose m00 k p00)^ 1)
           (ap (fun r => r^) (ap_compose m40 k p40)^)).
    - exact (ap_bc_left k (ap m04 p04) r (ap m44 p44)
       @ concat2 (concat2 (ap_compose m04 k p04)^ 1)
           (ap (fun r => r^) (ap_compose m44 k p44)^)).
  Defined.
End BicoconeMarkedSquare.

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
  (s : PathSquare (ap m00 p00 @ l @ (ap m40 p40)^)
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
    (sq_GGcc (p0x:=t) (p1x:=b)
       (concat_p1 (1 @ l) @ concat_1p l)^
       (concat_p1 (1 @ r) @ concat_1p r)^) s.
  revert s; destruct t, l, r; intro s.
  change (idpath (m00 x00) @ b = idpath (m00 x00) @ idpath (m00 x00)) in s; revert s.
  equiv_intro (equiv_1p_q1 (p:=b) (q:=idpath (m00 x00))) s.
  revert b s; apply paths_ind_r; reflexivity.
Defined.

Section Bicocones.
  Context {A00 A02 A04 A20 A22 A24 A40 A42 A44 : Type}
    {f01 : A02 -> A00} {f03 : A02 -> A04}
    {f10 : A20 -> A00} {f12 : A22 -> A02} {f14 : A24 -> A04}
    {f21 : A22 -> A20} {f23 : A22 -> A24}
    {f30 : A20 -> A40} {f32 : A22 -> A42} {f34 : A24 -> A44}
    {f41 : A42 -> A40} {f43 : A42 -> A44}
    (H11 : f01 o f12 == f10 o f21) (H13 : f03 o f12 == f14 o f23)
    (H31 : f41 o f32 == f30 o f21) (H33 : f43 o f32 == f34 o f23).

  Definition normalized_bicocone {Z : Type}
    (m00 : A00 -> Z) (m04 : A04 -> Z) (m40 : A40 -> Z) (m44 : A44 -> Z) :=
    { l : m00 o f10 == m40 o f30 & { r : m04 o f14 == m44 o f34 &
    { t : m00 o f01 == m04 o f03 & { b : m40 o f41 == m44 o f43 &
    forall a : A22, PathSquare
      (ap m00 (H11 a) @ l (f21 a) @ (ap m40 (H31 a))^)
      (ap m04 (H13 a) @ r (f23 a) @ (ap m44 (H33 a))^)
      (t (f12 a)) (b (f32 a)) }}}}.

  Definition postcompose_bicocone {Z W : Type}
    {m00 : A00 -> Z} {m04 : A04 -> Z} {m40 : A40 -> Z} {m44 : A44 -> Z}
    (k : Z -> W) (d : normalized_bicocone m00 m04 m40 m44)
    : normalized_bicocone (k o m00) (k o m04) (k o m40) (k o m44).
  Proof.
    snrefine ((fun a => ap k (d.1 a)); (fun a => ap k (d.2.1 a));
      (fun a => ap k (d.2.2.1 a)); (fun a => ap k (d.2.2.2.1 a)); _).
    intro a.
    exact (bc_source_postcompose m00 m04 m40 m44
      (H11 a) (H13 a) (H31 a) (H33 a)
      (d.1 (f21 a)) (d.2.1 (f23 a)) (d.2.2.1 (f12 a)) (d.2.2.2.1 (f32 a))
      k (d.2.2.2.2 a)).
  Defined.

End Bicocones.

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

Section DirectColumnsNF.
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

  Section Decode.
    Context {Z : Type} {m00 : A00 -> Z} {m04 : A04 -> Z}
      {m40 : A40 -> Z} {m44 : A44 -> Z}
      (d : normalized_bicocone H11 H13 H31 H33 m00 m04 m40 m44).

    Definition decode_columns_left_nf : Pushout f10 f30 -> Z
      := Pushout_rec Z m00 m40 d.1.

    Definition decode_columns_right_nf : Pushout f14 f34 -> Z
      := Pushout_rec Z m04 m44 d.2.1.

    Definition decode_columns_glue_nf
      : decode_columns_left_nf o left == decode_columns_right_nf o right.
    Proof.
      refine (pushout_homotopy_extend f12 f32 _ _ (d.2.2.1; d.2.2.2.1; _)).
      intro a.
      exact (sq_tr (sq_GGcc
        (rec_glue f21 f01 f41 H11 H31 m00 m40 d.1 a)^
        (rec_glue f23 f03 f43 H13 H33 m04 m44 d.2.1 a)^
        (d.2.2.2.2 a))).
    Defined.

    Definition decode_columns_nf : Pushout left right -> Z
      := Pushout_rec Z decode_columns_left_nf decode_columns_right_nf decode_columns_glue_nf.
  End Decode.

  Definition encode_columns_nf (Z : Type) (u : Pushout left right -> Z)
    : normalized_bicocone H11 H13 H31 H33
        (u o pushl o pushl) (u o pushr o pushl) (u o pushl o pushr) (u o pushr o pushr).
  Proof.
    pose (l := u o pushl).
    pose (r := u o pushr).
    pose (s := pushout_homotopy_restrict f12 f32 (l o left) (r o right)
      (fun a => ap u (pglue a))).
    snrefine ((fun a => ap l (pglue a)); (fun a => ap r (pglue a)); s.1; s.2.1; _).
    intro a.
    exact (sq_GGcc (column_map_glue f21 f01 f41 H11 H31 l a)
       (column_map_glue f23 f03 f43 H13 H33 r a) (sq_tr^-1 (s.2.2 a))).
  Defined.
End DirectColumnsNF.
End DirectNoFunext.

Module PointwiseRecursors.
Import PathSquareOrdinary.
Import DirectNoFunext.

Local Open Scope path_scope.

Definition pushout_rec_homotopy_nf
  {A B C Z : Type} {f : A -> B} {g : A -> C}
  (u u' : B -> Z) (v v' : C -> Z)
  (p : u o f == v o g) (q : u' o f == v' o g)
  (h : u == u') (k : v == v')
  (s : forall a, PathSquare (h (f a)) (k (g a)) (p a) (q a))
  : Pushout_rec Z u v p == Pushout_rec Z u' v' q
  := pushout_homotopy_extend f g _ _
       (h; k; fun a => sq_ccGG (Pushout_rec_beta_pglue Z u v p a)^
         (Pushout_rec_beta_pglue Z u' v' q a)^ (s a)).

Definition pushout_rec_eta_nf
  {A B C Z : Type} {f : A -> B} {g : A -> C} (u : Pushout f g -> Z)
  : Pushout_rec Z (u o pushl) (u o pushr) (fun a => ap u (pglue a)) == u
  := pushout_homotopy_extend f g _ u
      (fun _ => 1; fun _ => 1;
       fun a => sq_ccGc (Pushout_rec_beta_pglue Z (u o pushl) (u o pushr)
            (fun a => ap u (pglue a)) a)^ (sq_refl_v (ap u (pglue a)))).

Definition homotopy_pathover_nf {X Z : Type} {u v : X -> Z}
  {x y : X} (p : x = y) (l : u x = v x) (r : u y = v y)
  : (transport (fun z => u z = v z) p l = r)
    <~> PathSquare l r (ap u p) (ap v p).
Proof. destruct p; exact (sq_path oE equiv_p1_1q). Defined.

Definition homotopy_square_nf {X Z : Type} {u v : X -> Z} (h : u == v)
  {x y : X} (p : x = y) : PathSquare (h x) (h y) (ap u p) (ap v p)
  := homotopy_pathover_nf p _ _ (apD h p).

Local Lemma square_change_right_refl_nf {A : Type} {a b : A} {l r : a = b}
  (q : l = r) : sq_GGcc 1 q (sq_refl_h l) = sq_G1 q.
Proof. destruct q; reflexivity. Defined.

Local Lemma square_compare_refl_nf {A : Type} {a b : A} {l r : a = b}
  (p q : l = r) (H : sq_GGcc p q (sq_refl_h l) = sq_refl_h r)
  : p = q.
Proof.
  destruct p.
  apply (equiv_inj sq_G1).
  exact (H^ @ square_change_right_refl_nf q).
Defined.

Lemma square_homotopy_comparison_pathover_nf {X Z : Type} {u v : X -> Z}
  {h k : u == v} {x y : X} (p : x = y) (l : h x = k x) (r : h y = k y)
  (s : sq_GGcc l r (homotopy_square_nf h p) = homotopy_square_nf k p)
  : transport (fun z => h z = k z) p l = r.
Proof.
  destruct p.
  exact (square_compare_refl_nf l r s).
Defined.

Definition pushout_2homotopy_nf {A B C Z : Type} {f : A -> B} {g : A -> C}
  {u v : Pushout f g -> Z} (h k : u == v)
  (l : forall b, h (pushl b) = k (pushl b))
  (r : forall c, h (pushr c) = k (pushr c))
  (s : forall a, sq_GGcc (l (f a)) (r (g a)) (homotopy_square_nf h (pglue a))
     = homotopy_square_nf k (pglue a))
  : h == k
  := Pushout_ind (fun z => h z = k z) l r (fun a =>
       square_homotopy_comparison_pathover_nf (pglue a) (l (f a)) (r (g a)) (s a)).
End PointwiseRecursors.

Module HomotopySquareNF.
Import PathSquareOrdinary.
Import DirectNoFunext PointwiseRecursors.

Local Open Scope path_scope.

Lemma homotopy_square_refl_nf {X Z : Type} {u v : X -> Z} (h : u == v) (x : X)
  : homotopy_square_nf h (idpath x) = sq_refl_h (h x).
Proof. reflexivity. Defined.

Local Lemma refl_h_vconcat_nf {Z : Type} {a b c : Z} (p : a = b) (q : b = c)
  : sq_concat_v (sq_refl_h p) (sq_refl_h q) = sq_refl_h (p @ q).
Proof. destruct q, p; reflexivity. Defined.

Lemma homotopy_square_vconcat_nf {X Z : Type} {u v w : X -> Z}
  (h : u == v) (k : v == w)
  {x y : X} (p : x = y)
  : homotopy_square_nf (fun t => h t @ k t) p
    = sq_concat_v (homotopy_square_nf h p) (homotopy_square_nf k p).
Proof.
  destruct p; rewrite !homotopy_square_refl_nf.
  exact (refl_h_vconcat_nf (h x) (k x))^.
Defined.

Local Lemma refl_h_flip_v_nf {Z : Type} {a b : Z} (p : a = b)
  : sq_flip_v (sq_refl_h p) = sq_refl_h p^.
Proof. destruct p; reflexivity. Defined.

Lemma homotopy_square_vinverse_nf {X Z : Type} {u v : X -> Z}
  (h : u == v) {x y : X} (p : x = y)
  : homotopy_square_nf (fun t => (h t)^) p
    = sq_flip_v (homotopy_square_nf h p).
Proof.
  destruct p; rewrite !homotopy_square_refl_nf.
  exact (refl_h_flip_v_nf (h x))^.
Defined.

Lemma homotopy_square_precompose_nf {X Y Z : Type} {u v : Y -> Z}
  (h : u == v) (f : X -> Y) {x y : X} (p : x = y)
  : homotopy_square_nf (fun t => h (f t)) p
    = sq_ccGG (ap_compose f u p)^ (ap_compose f v p)^
      (homotopy_square_nf h (ap f p)).
Proof. destruct p; reflexivity. Defined.

Lemma pushout_homotopy_extend_square_beta_nf
  {A B C Z : Type} (f : A -> B) (g : A -> C)
  (u v : Pushout f g -> Z) (d : PushoutHomotopyData f g u v) (a : A)
  : homotopy_square_nf (pushout_homotopy_extend f g u v d) (pglue a)
    = d.2.2 a.
Proof.
  unfold homotopy_square_nf, pushout_homotopy_extend.
  rewrite Pushout_ind_beta_pglue.
  apply (eisretr (homotopy_pathover_nf (pglue a) (d.1 (f a)) (d.2.1 (g a)))).
Defined.
End HomotopySquareNF.

Module CentralEtaSquareNF.
Import PathSquareOrdinary.

Local Open Scope path_scope.

Local Definition sandwich_unit {Z : Type} {a b : Z} (h : a = b)
  : h = (1 @ h) @ 1^ := (concat_p1 (1 @ h) @ concat_1p h)^.

(** The recursor and original maps have judgmentally identical corner values.
    Thus the whiskered inner eta homotopies contribute only two changes to
    the vertical paths of the original square. *)
Lemma central_eta_square_pasting_nf {Z : Type} {a00 a10 a01 a11 : Z}
  {h0 : a00 = a10} {h1 : a01 = a11}
  {l l' ln : a00 = a01} {r r' rn : a10 = a11}
  (map_l : l = ln) (map_r : r = rn)
  (rec_l : l' = ln) (rec_r : r' = rn)
  (s : PathSquare h0 h1 l r)
  : sq_GGcc (sandwich_unit h0) (sandwich_unit h1)
      (sq_tr (sq_GGcc rec_l^ rec_r^ (sq_GGcc map_l map_r (sq_tr^-1 s))))
    = sq_concat_v (sq_concat_v (sq_1G (rec_l @ map_l^)) s)
        (sq_flip_v (sq_1G (rec_r @ map_r^))).
Proof.
  destruct map_l, map_r, rec_l, rec_r.
  revert s; destruct h0, l', r'; intro s.
  change (idpath a00 = idpath a00 @ h1) in s; revert s.
  equiv_intro (equiv_p1_1q (p:=idpath a00) (q:=h1)) s.
  revert h1 s; apply paths_ind; reflexivity.
Defined.
End CentralEtaSquareNF.

Module WhiskeredUnitsNF.
Import DirectNoFunext.
Local Open Scope path_scope.

Definition pat_unit_nf {X : Type} {x y : X} (p : x = y)
  : 1 @ p @ 1 = p := concat_p1 (1 @ p) @ concat_1p p.

Lemma split_units_nf {X Z : Type} (u : X -> Z) {x y : X} (p : x = y)
  : DirectNoFunext.ap_bc_left u 1 p 1 @ pat_unit_nf (ap u p) = ap (ap u) (pat_unit_nf p).
Proof. destruct p; reflexivity. Defined.

Local Lemma split_units_natural_nf {Z : Type} {x y : Z} {p q : x = y} (e : p = q)
  : concat2 (concat2 1 e) 1 @ pat_unit_nf q = pat_unit_nf p @ e.
Proof.
  destruct e; exact (concat_1p (pat_unit_nf p) @ (concat_p1 (pat_unit_nf p))^).
Defined.

Lemma compare_whiskered_units_nf {X Z : Type} {x y : X} {a b : Z}
  (f g : (x = y) -> (a = b)) (e : f == g) (m : x = y)
  (l : f (1 @ m @ 1) = 1 @ f m @ 1)
  (r : g (1 @ m @ 1) = 1 @ g m @ 1)
  (pl : l @ pat_unit_nf (f m) = ap f (pat_unit_nf m))
  (pr : r @ pat_unit_nf (g m) = ap g (pat_unit_nf m))
  : e (1 @ m @ 1) @ r = l @ concat2 (concat2 1 (e m)) 1.
Proof.
  apply (cancelR _ _ (pat_unit_nf (g m))).
  refine (concat_pp_p _ _ _ @ concat2 1 pr @ _).
  refine ((concat_Ap e (pat_unit_nf m))^ @ concat2 pl^ 1 @ _).
  refine (concat_pp_p _ _ _ @ concat2 1 (split_units_natural_nf (e m))^ @ _).
  exact (concat_pp_p _ _ _)^.
Defined.
End WhiskeredUnitsNF.

Module EtaGlueSharedNF.
Import PathSquareOrdinary WhiskeredUnitsNF.
Import DirectNoFunext PointwiseRecursors HomotopySquareNF.

Local Open Scope path_scope.

Definition sq_1G_change_horizontal_nf {Z : Type} {x y : Z}
  {p p' q q' : x = y} (l : p = p') (r : q = q') (e : p = q)
  : sq_ccGG l r (sq_1G e) = sq_1G (l^ @ e @ r).
Proof. destruct l, r, e, p; reflexivity. Defined.

Local Definition sq_1G_change_input_nf {Z : Type} {x y : Z}
  {p q : x = y} (l : p = q) : sq_ccGc l^ (sq_refl_v q) = sq_1G l.
Proof. destruct l, p; reflexivity. Defined.

Definition pushout_rec_eta_square_beta_nf
  {A B C Z : Type} {f : A -> B} {g : A -> C} (u : Pushout f g -> Z) (a : A)
  : homotopy_square_nf (pushout_rec_eta_nf u) (pglue a)
    = sq_1G (Pushout_rec_beta_pglue Z (u o pushl) (u o pushr) (fun a => ap u (pglue a)) a).
Proof.
  unfold pushout_rec_eta_nf.
  rewrite pushout_homotopy_extend_square_beta_nf.
  apply sq_1G_change_input_nf.
Defined.

Definition eta_ap_nf {A B C Z : Type} {f : A -> B} {g : A -> C}
  (u : Pushout f g -> Z) {b : B} {c : C}
  (p : pushl b = pushr c)
  : ap (Pushout_rec Z (u o pushl) (u o pushr) (fun a => ap u (pglue a))) p = ap u p
  := sq_1G^-1 (homotopy_square_nf (pushout_rec_eta_nf u) p).

Lemma eta_ap_nf_split
  {A B C Z : Type} {f : A -> B} {g : A -> C}
  (u : Pushout f g -> Z) {b b' : B} {c c' : C}
  (p : b = b') (q : c = c')
  (m : pushl b' = pushr c') (w : pushl b = pushr c)
  (beta : w = ap pushl p @ m @ (ap pushr q)^)
  : eta_ap_nf u w @ ap_split_glue pushl pushr p q m w beta u
    = ap_split_glue pushl pushr p q m w beta
       (Pushout_rec Z (u o pushl) (u o pushr) (fun a => ap u (pglue a)))
      @ concat2 (concat2 1 (eta_ap_nf u m)) 1.
Proof.
  destruct p, q.
  revert w beta; apply paths_ind_r.
  cbn [ap ap_compose inverse concat2].
  unfold ap_split_glue; cbn [ap ap_compose inverse concat2].
  pose (uu := Pushout_rec Z (u o pushl) (u o pushr) (fun a => ap u (pglue a))).
  pose (su := DirectNoFunext.ap_bc_left u 1 m 1).
  pose (sv := DirectNoFunext.ap_bc_left uu 1 m 1).
  refine (concat2 1 (pat_unit_nf su) @ _ @ (concat2 (pat_unit_nf sv) 1)^).
  exact (compare_whiskered_units_nf (x:=pushl b) (y:=pushr c)
      (a:=u (pushl b)) (b:=u (pushr c)) (ap uu) (ap u) (fun p => eta_ap_nf u p)
    m sv su (split_units_nf uu m) (split_units_nf u m)).
Defined.

Lemma eta_ap_nf_beta {A B C Z : Type} {f : A -> B} {g : A -> C}
  (u : Pushout f g -> Z) (a : A)
  : eta_ap_nf u (pglue a)
    = Pushout_rec_beta_pglue Z (u o pushl) (u o pushr)
        (fun a => ap u (pglue a)) a.
Proof.
  unfold eta_ap_nf.
  rewrite pushout_rec_eta_square_beta_nf.
  apply eissect.
Defined.

Local Lemma sides_eta_cancel_nf {Y : Type} {a b c d e f : Y}
  (l : a = b) (e0 : b = c) (r : d = c)
  (b1 : b = e) (c1 : c = f) (corr : e = f)
  (nat : e0 @ c1 = b1 @ corr)
  : l @ e0 @ r^ = ((l @ b1) @ corr) @ (r @ c1)^.
Proof.
  destruct l, r, c1.
  rewrite !concat_1p, !concat_p1.
  exact ((concat_p1 e0)^ @ nat).
Defined.

Lemma column_rec_eta_side_square_nf
  {A B C A' B' C' Z : Type} {f : A -> B} {g : A -> C}
  {f' : A' -> B'} {g' : A' -> C'}
  (h : A -> A') (k : B -> B') (l : C -> C')
  (p : k o f == f' o h) (q : l o g == g' o h)
  (u : Pushout f' g' -> Z) (a : A)
  : homotopy_square_nf (fun x => pushout_rec_eta_nf u (functor_pushout h k l p q x))
        (pglue a)
    = sq_1G (DirectNoFunext.rec_glue h k l p q (u o pushl) (u o pushr)
          (fun a => ap u (pglue a)) a @ (column_map_glue h k l p q u a)^).
Proof.
  pose (F := functor_pushout h k l p q).
  pose (vv := Pushout_rec Z (u o pushl) (u o pushr) (fun a => ap u (pglue a))).
  pose (m := pglue (h a) : pushl (f' (h a)) = pushr (g' (h a))).
  pose (w := ap F (pglue a)).
  pose (beta := functor_pushout_beta_pglue (h:=h) (k:=k) (l:=l) (p:=p) (q:=q) a
            @ concat2 1 (ap_V pushr (q a))).
  pose (l1 := ap_compose F vv (pglue a)).
  pose (r1 := ap_compose F u (pglue a)).
  pose (s1 := ap_split_glue pushl pushr (p a) (q a) m w beta vv).
  pose (s2 := ap_split_glue pushl pushr (p a) (q a) m w beta u).
  pose (eb := Pushout_rec_beta_pglue Z (u o pushl) (u o pushr) (fun a => ap u (pglue a)) (h a)).
  pose (u1 := idpath (ap (u o pushl) (p a))).
  pose (u2 := idpath ((ap (u o pushr) (q a))^)).
  pose (cw := concat2 (concat2 u1 eb) u2).
  refine (homotopy_square_precompose_nf (pushout_rec_eta_nf u) F (pglue a) @ _).
  refine (ap (sq_ccGG l1^ r1^) (eisretr sq_1G (homotopy_square_nf (pushout_rec_eta_nf u) w))^ @ _).
  refine (sq_1G_change_horizontal_nf l1^ r1^ (eta_ap_nf u w) @ _).
  apply (ap sq_1G).
  refine (concat2 (concat2 (inv_V l1) 1) 1 @ _).
  change (l1 @ eta_ap_nf u w @ r1^ = ((l1 @ s1) @ cw) @ (r1 @ s2)^).
  apply sides_eta_cancel_nf.
  pose proof (eta_ap_nf_split u (p a) (q a) m w beta) as rel.
  exact (rel @ ap (fun b => s1 @ concat2 (concat2 u1 b) u2) (eta_ap_nf_beta u (h a))).
Defined.
End EtaGlueSharedNF.

Module FlatRecSharedNF.
Import PathSquareOrdinary WhiskeredUnitsNF.
Import DirectNoFunext PointwiseRecursors HomotopySquareNF EtaGlueSharedNF.

Local Open Scope path_scope.

Local Lemma concat2_middle_distributes_nf {Z : Type} {a b c d : Z}
  (l : a = b) (r : c = d) {p q s : b = c} (u : p = q) (v : q = s)
  : concat2 (concat2 (idpath l) (u @ v)) (idpath r)
    = concat2 (concat2 (idpath l) u) (idpath r) @ concat2 (concat2 (idpath l) v) (idpath r).
Proof. destruct u, v; reflexivity. Defined.

Local Lemma concat2_middle_inverse_nf {Z : Type} {a b c d : Z}
  (l : a = b) (r : c = d) {p q : b = c} (u : p = q)
  : concat2 (concat2 (idpath l) u^) (idpath r)
    = (concat2 (concat2 (idpath l) u) (idpath r))^.
Proof. destruct u; reflexivity. Defined.

Local Lemma glue_compare_nf {Y : Type} {a b c d e f g h : Y}
  (l : a = b) (L : b = e) (Lb : e = g)
  (r : d = c) (R : c = f) (Rb : f = h)
  (B : g = h) (E : b = c)
  (p : E @ R = L @ (Lb @ B @ Rb^))
  : l @ E @ r^ = (l @ L @ Lb) @ B @ (r @ R @ Rb)^.
Proof.
  destruct l, r, L, R, Lb, Rb.
  rewrite !concat_1p, !concat_p1.
  exact ((concat_p1 E)^ @ p @ concat_1p _ @ concat_p1 _ @ concat_1p _).
Defined.

Section FlatRecursorCongruence.
  Context {A B C Z : Type} {f : A -> B} {g : A -> C}
    (l : B -> Z) (r : C -> Z)
    (u v : l o f == r o g) (e : u == v).
  Let U := Pushout_rec Z l r u.
  Let V := Pushout_rec Z l r v.

  Definition flat_rec_homotopy_nf : U == V
    := pushout_rec_homotopy_nf l l r r u v (fun _ => 1) (fun _ => 1)
         (fun a => sq_1G (e a)).

  Definition flat_rec_ap_nf {b : B} {c : C} (p : pushl b = pushr c)
    : ap U p = ap V p
    := sq_1G^-1 (homotopy_square_nf flat_rec_homotopy_nf p).

  Local Lemma flat_rec_ap_nf_split {b b' : B} {c c' : C}
    (p : b = b') (q : c = c') (m : pushl b' = pushr c')
    (w : pushl b = pushr c) (beta : w = ap pushl p @ m @ (ap pushr q)^)
    : flat_rec_ap_nf w @ ap_split_glue pushl pushr p q m w beta V
      = ap_split_glue pushl pushr p q m w beta U
        @ concat2 (concat2 1 (flat_rec_ap_nf m)) 1.
  Proof.
    destruct p, q.
    revert w beta; apply paths_ind_r.
    cbn [ap ap_compose inverse concat2].
    unfold ap_split_glue; cbn [ap ap_compose inverse concat2].
    pose (su := DirectNoFunext.ap_bc_left V 1 m 1).
    pose (sv := DirectNoFunext.ap_bc_left U 1 m 1).
    refine (concat2 1 (pat_unit_nf su) @ _ @ (concat2 (pat_unit_nf sv) 1)^).
    exact (compare_whiskered_units_nf (x:=pushl b) (y:=pushr c)
      (a:=V (pushl b)) (b:=V (pushr c)) (ap U) (ap V) (fun p => flat_rec_ap_nf p)
      m sv su (split_units_nf U m) (split_units_nf V m)).
  Defined.

  Local Lemma flat_rec_square_nf_beta (a : A)
    : homotopy_square_nf flat_rec_homotopy_nf (pglue a)
      = sq_1G (Pushout_rec_beta_pglue Z l r u a @ e a
                @ (Pushout_rec_beta_pglue Z l r v a)^).
  Proof.
    unfold flat_rec_homotopy_nf, pushout_rec_homotopy_nf.
    rewrite pushout_homotopy_extend_square_beta_nf.
    refine (sq_1G_change_horizontal_nf _ _ _ @ _).
    exact (ap sq_1G (concat2 (concat2 (inv_V _) 1) 1)).
  Defined.

  Local Lemma flat_rec_ap_nf_beta (a : A)
    : flat_rec_ap_nf (pglue a)
      = Pushout_rec_beta_pglue Z l r u a @ e a @ (Pushout_rec_beta_pglue Z l r v a)^.
  Proof. unfold flat_rec_ap_nf; rewrite flat_rec_square_nf_beta; apply eissect. Defined.

  Lemma column_flat_rec_side_square_nf
    {A0 B0 C0 : Type} {f0 : A0 -> B0} {g0 : A0 -> C0}
    (h : A0 -> A) (k : B0 -> B) (j : C0 -> C)
    (p : k o f0 == f o h) (q : j o g0 == g o h) (a : A0)
    : homotopy_square_nf (fun x => flat_rec_homotopy_nf (functor_pushout h k j p q x))
          (pglue a)
      = sq_1G (DirectNoFunext.rec_glue h k j p q l r u a
            @ concat2 (concat2 1 (e (h a))) 1
            @ (DirectNoFunext.rec_glue h k j p q l r v a)^).
  Proof.
    pose (F := functor_pushout h k j p q).
    pose (m := pglue (h a) : pushl (f (h a)) = pushr (g (h a))).
    pose (w := ap F (pglue a)).
    pose (beta := functor_pushout_beta_pglue (h:=h) (k:=k) (l:=j) (p:=p) (q:=q) a
              @ concat2 1 (ap_V pushr (q a))).
    pose (l1 := ap_compose F U (pglue a)).
    pose (r1 := ap_compose F V (pglue a)).
    pose (s1 := ap_split_glue pushl pushr (p a) (q a) m w beta U).
    pose (s2 := ap_split_glue pushl pushr (p a) (q a) m w beta V).
    pose (eu := Pushout_rec_beta_pglue Z l r u (h a)).
    pose (ev := Pushout_rec_beta_pglue Z l r v (h a)).
    pose (pl := ap l (p a)).
    pose (pr := (ap r (q a))^).
    pose (fn := fun p q : l (f (h a)) = r (g (h a)) => fun e : p = q =>
      concat2 (concat2 (idpath pl) e) (idpath pr)).
    refine (homotopy_square_precompose_nf flat_rec_homotopy_nf F (pglue a) @ _).
    refine (ap (sq_ccGG l1^ r1^) (eisretr sq_1G (homotopy_square_nf flat_rec_homotopy_nf w))^ @ _).
    refine (sq_1G_change_horizontal_nf l1^ r1^ (flat_rec_ap_nf w) @ _).
    apply (ap sq_1G).
    refine (concat2 (concat2 (inv_V l1) 1) 1 @ _).
    change (l1 @ flat_rec_ap_nf w @ r1^ =
         (l1 @ s1 @ fn _ _ eu) @ fn _ _ (e (h a)) @ (r1 @ s2 @ fn _ _ ev)^).
    apply glue_compare_nf.
    refine (flat_rec_ap_nf_split (p a) (q a) m w beta @ _).
    refine (ap (fun b => s1 @ fn _ _ b) (flat_rec_ap_nf_beta (h a)) @ _).
    apply (ap (fun b => s1 @ b)).
    exact (concat2_middle_distributes_nf pl pr (eu @ e (h a)) ev^
        @ concat2 (concat2_middle_distributes_nf pl pr eu (e (h a)))
            (concat2_middle_inverse_nf pl pr ev)).
  Defined.
End FlatRecursorCongruence.
End FlatRecSharedNF.

Module DecoderEtaFused.
Import PathSquareOrdinary.
Import DirectNoFunext PointwiseRecursors HomotopySquareNF EtaGlueSharedNF CentralEtaSquareNF.

Local Open Scope path_scope.

Local Lemma sandwich_square_nf {Z : Type} {a b c d : Z}
  (l : a = b) (r : c = d) (h : b = d)
  : PathSquare l r ((l @ h) @ r^) h.
Proof. destruct r, h, l; exact sq_id. Defined.

Local Definition sandwich_unit_nf {Z : Type} {a b : Z} (h : a = b)
  : h = (1 @ h) @ 1^ := (concat_p1 (1 @ h) @ concat_1p h)^.

Section DecoderEta.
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

  Context {Z : Type} (u : Pushout left right -> Z).
  Local Definition cu_l := u o pushl.
  Local Definition cu_r := u o pushr.
  Local Definition cu_glue (a : Pushout f12 f32) := ap u (pglue a).
  Local Definition data_u := encode_columns_nf H11 H13 H31 H33 Z u.
  Local Definition dec_l := decode_columns_left_nf H11 H13 H31 H33 data_u.
  Local Definition dec_r := decode_columns_right_nf H11 H13 H31 H33 data_u.
  Local Definition dec_glue := decode_columns_glue_nf H11 H13 H31 H33 data_u.

  Local Definition el : dec_l == cu_l := pushout_rec_eta_nf cu_l.
  Local Definition er : dec_r == cu_r := pushout_rec_eta_nf cu_r.

  Local Definition conjugated_glue (a : Pushout f12 f32)
    : dec_l (left a) = dec_r (right a)
    := el (left a) @ cu_glue a @ (er (right a))^.

  Local Definition point_step_l (a : A02) : dec_glue (pushl a) = conjugated_glue (pushl a)
    := sandwich_unit_nf (cu_glue (pushl a)).
  Local Definition point_step_r (a : A42) : dec_glue (pushr a) = conjugated_glue (pushr a)
    := sandwich_unit_nf (cu_glue (pushr a)).

  Local Definition map_l (a : A22)
    := column_map_glue f21 f01 f41 H11 H31 (u o pushl) a.
  Local Definition map_r (a : A22)
    := column_map_glue f23 f03 f43 H13 H33 (u o pushr) a.
  Local Definition rec_l (a : A22)
    := DirectNoFunext.rec_glue f21 f01 f41 H11 H31 ((u o pushl) o pushl)
        ((u o pushl) o pushr) (fun a => ap (u o pushl) (pglue a)) a.
  Local Definition rec_r (a : A22)
    := DirectNoFunext.rec_glue f23 f03 f43 H13 H33 ((u o pushr) o pushl)
        ((u o pushr) o pushr) (fun a => ap (u o pushr) (pglue a)) a.

  Definition decoder_eta_nf
    : decode_columns_nf H11 H13 H31 H33 data_u == u.
  Proof.
    assert (cube : forall a : A22,
      sq_GGcc (point_step_l (f12 a)) (point_step_r (f32 a))
        (homotopy_square_nf dec_glue (pglue a))
      = homotopy_square_nf conjugated_glue (pglue a)).
    {
      intro a.
      unfold dec_glue, decode_columns_glue_nf.
      rewrite pushout_homotopy_extend_square_beta_nf.
      refine (central_eta_square_pasting_nf (map_l a) (map_r a) (rec_l a) (rec_r a)
        (homotopy_square_nf cu_glue (pglue a)) @ _).
      symmetry.
      unfold conjugated_glue.
      rewrite !homotopy_square_vconcat_nf, homotopy_square_vinverse_nf.
      pose proof (column_rec_eta_side_square_nf f21 f01 f41 H11 H31 cu_l a) as hl.
      pose proof (column_rec_eta_side_square_nf f23 f03 f43 H13 H33 cu_r a) as hr.
      change (homotopy_square_nf (fun x => el (left x)) (pglue a)
        = sq_1G (rec_l a @ (map_l a)^)) in hl.
      change (homotopy_square_nf (fun x => er (right x)) (pglue a)
        = sq_1G (rec_r a @ (map_r a)^)) in hr.
      rewrite hl, hr; reflexivity.
    }
    pose (e := pushout_2homotopy_nf dec_glue conjugated_glue point_step_l point_step_r cube).
    refine (pushout_homotopy_extend left right _ u (el; er; _)).
    intro a.
    refine (sq_ccGc _ (sandwich_square_nf (el (left a)) (er (right a)) (cu_glue a))).
    exact ((Pushout_rec_beta_pglue Z dec_l dec_r dec_glue a @ e a)^).
  Defined.
End DecoderEta.
End DecoderEtaFused.

Module FlatBicoconeRelationNF.
Import PathSquareOrdinary.
Import DirectNoFunext.

Local Open Scope path_scope.

Lemma sq_GGGG_concat_nf {X : Type} {a b c d : X}
  {l l' l'' : a = b} {r r' r'' : c = d} {t t' t'' : a = c} {e e' e'' : b = d}
  (p : l = l') (q : r = r') (v : t = t') (w : e = e')
  (p' : l' = l'') (q' : r' = r'') (v' : t' = t'') (w' : e' = e'')
  (s : PathSquare l r t e)
  : sq_GGGG (p @ p') (q @ q') (v @ v') (w @ w') s
    = sq_GGGG p' q' v' w' (sq_GGGG p q v w s).
Proof. destruct p, q, v, w, p', q', v', w'; reflexivity. Defined.

Lemma sq_GGGG_inverse_cancel_nf {X : Type} {a b c d : X}
  {l l' : a = b} {r r' : c = d} {t t' : a = c} {e e' : b = d}
  (p : l = l') (q : r = r') (v : t = t') (w : e = e')
  (s : PathSquare l r t e)
  : sq_GGGG p^ q^ v^ w^ (sq_GGGG p q v w s) = s.
Proof. destruct p, q, v, w; reflexivity. Defined.

Local Lemma whisker_both_concat_nf {X : Type} {a b c d : X}
  (l : a = b) (r : c = d) {p q s : b = c} (j : p = q) (k : q = s)
  : concat2 (concat2 (idpath l) (j @ k)) (idpath r)
    = concat2 (concat2 (idpath l) j) (idpath r)
      @ concat2 (concat2 (idpath l) k) (idpath r).
Proof. destruct j, k; reflexivity. Defined.

Local Lemma whisker_both_inverse_nf {X : Type} {a b c d : X}
  (l : a = b) (r : c = d) {p q : b = c} (j : p = q)
  : concat2 (concat2 (idpath l) j^) (idpath r) =
    (concat2 (concat2 (idpath l) j) (idpath r))^.
Proof. destruct j; reflexivity. Defined.

Section MarkedFlatDataNF.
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

  Context {Z : Type}
    (m00 : A00 -> Z) (m04 : A04 -> Z) (m40 : A40 -> Z) (m44 : A44 -> Z).

  Local Notation FlatBicoconeNF := (normalized_bicocone H11 H13 H31 H33 m00 m04 m40 m44).

  Local Definition change_l_nf {d d' : FlatBicoconeNF} (e : d.1 == d'.1) (a : A22)
    := concat2 (concat2 (idpath (ap m00 (H11 a))) (e (f21 a))) (idpath ((ap m40 (H31 a))^)).
  Local Definition change_r_nf {d d' : FlatBicoconeNF} (e : d.2.1 == d'.2.1) (a : A22)
    := concat2 (concat2 (idpath (ap m04 (H13 a))) (e (f23 a))) (idpath ((ap m44 (H33 a))^)).

  Definition FlatRelNF (d d' : FlatBicoconeNF) :=
    { l : d.1 == d'.1 &
    { r : d.2.1 == d'.2.1 &
    { t : d.2.2.1 == d'.2.2.1 &
    { b : d.2.2.2.1 == d'.2.2.2.1 &
    forall a : A22, sq_GGGG (change_l_nf l a) (change_r_nf r a)
      (t (f12 a)) (b (f32 a)) (d.2.2.2.2 a) = d'.2.2.2.2 a }}}}.

  Definition fl_rel_comp_nf {d d' d'' : FlatBicoconeNF}
    (e : FlatRelNF d d') (f : FlatRelNF d' d'') : FlatRelNF d d''.
  Proof.
    snrefine ((fun a => e.1 a @ f.1 a);
       (fun a => e.2.1 a @ f.2.1 a); (fun a => e.2.2.1 a @ f.2.2.1 a);
       (fun a => e.2.2.2.1 a @ f.2.2.2.1 a); _).
    intro a.
    unfold change_l_nf, change_r_nf.
    rewrite !whisker_both_concat_nf.
    refine (sq_GGGG_concat_nf _ _ _ _ _ _ _ _ _ @ _).
    refine (_ @ f.2.2.2.2 a).
    exact (ap _ (e.2.2.2.2 a)).
  Defined.

  Definition fl_rel_inv_nf {d d' : FlatBicoconeNF}
    (e : FlatRelNF d d') : FlatRelNF d' d.
  Proof.
    snrefine ((fun a => (e.1 a)^); (fun a => (e.2.1 a)^);
      (fun a => (e.2.2.1 a)^); (fun a => (e.2.2.2.1 a)^); _).
    intro a.
    unfold change_l_nf, change_r_nf.
    rewrite !whisker_both_inverse_nf.
    refine (ap _ (e.2.2.2.2 a)^ @ _).
    exact (sq_GGGG_inverse_cancel_nf _ _ _ _ _).
  Defined.

End MarkedFlatDataNF.
End FlatBicoconeRelationNF.

Module DecodeBetaNF.
Import PathSquareOrdinary.
Import DirectNoFunext PointwiseRecursors HomotopySquareNF EtaGlueSharedNF FlatBicoconeRelationNF.

Local Open Scope path_scope.

Local Lemma sq_refl_h_change_both_nf {Z : Type} {x y : Z} {p q : x = y} (e : p = q)
  : sq_GGcc e e (sq_refl_h p) = sq_refl_h q.
Proof. destruct e; reflexivity. Defined.

Lemma homotopy_square_change_nf {X Z : Type} {u v : X -> Z} {h k : u == v}
  (e : h == k) {x y : X} (p : x = y)
  : sq_GGcc (e x) (e y) (homotopy_square_nf h p) = homotopy_square_nf k p.
Proof.
  destruct p.
  rewrite !homotopy_square_refl_nf.
  exact (sq_refl_h_change_both_nf (e x)).
Defined.

Lemma normalized_square_beta_nf {Z : Type}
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
  change (s' = sq_tr s) in beta.
  change (sq_tr^-1 s' = s).
  exact (ap (sq_tr^-1) beta @ eissect sq_tr s).
Defined.

Section DecodeBetaNF.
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

  Context {Z : Type}
    {m00 : A00 -> Z} {m04 : A04 -> Z} {m40 : A40 -> Z} {m44 : A44 -> Z}
    (d : normalized_bicocone H11 H13 H31 H33 m00 m04 m40 m44).

  Local Definition dfn := decode_columns_nf H11 H13 H31 H33 d.
  Local Definition bfn := encode_columns_nf H11 H13 H31 H33 Z dfn.
  Local Definition ul := decode_columns_left_nf H11 H13 H31 H33 d.
  Local Definition ur := decode_columns_right_nf H11 H13 H31 H33 d.
  Local Definition gg := decode_columns_glue_nf H11 H13 H31 H33 d.

  Local Definition comp_l (b : A20) : bfn.1 b = d.1 b
    := Pushout_rec_beta_pglue _ _ _ _ b.
  Local Definition comp_r (b : A24) : bfn.2.1 b = d.2.1 b
    := Pushout_rec_beta_pglue _ _ _ _ b.
  Local Definition comp_outer (a : Pushout f12 f32)
    : ap dfn (pglue a) = gg a
    := Pushout_rec_beta_pglue _ _ _ _ a.
  Local Definition comp_t (a : A02) : bfn.2.2.1 a = d.2.2.1 a
    := comp_outer (pushl a).
  Local Definition comp_b (a : A42) : bfn.2.2.2.1 a = d.2.2.2.1 a
    := comp_outer (pushr a).

  Definition enc_flat_beta_nf : FlatRelNF H11 H13 H31 H33 m00 m04 m40 m44 bfn d.
  Proof.
    snrefine (comp_l; comp_r; comp_t; comp_b; _).
    intro a.
    change (sq_GGGG (concat2 (concat2 1 (comp_l (f21 a))) 1)
        (concat2 (concat2 1 (comp_r (f23 a))) 1)
        (comp_t (f12 a)) (comp_b (f32 a))
        (sq_GGcc (column_map_glue f21 f01 f41 H11 H31 ul a)
          (column_map_glue f23 f03 f43 H13 H33 ur a)
          (sq_tr^-1 (homotopy_square_nf (fun x => ap dfn (pglue x)) (pglue a))))
        = d.2.2.2.2 a).
    apply normalized_square_beta_nf.
    refine (homotopy_square_change_nf comp_outer (pglue a) @ _).
    unfold gg, decode_columns_glue_nf.
    exact (pushout_homotopy_extend_square_beta_nf f12 f32 (ul o left) (ur o right) _ a).
  Defined.
End DecodeBetaNF.
End DecodeBetaNF.

Module DecodeCongNF.
Import PathSquareOrdinary.
Import DirectNoFunext PointwiseRecursors HomotopySquareNF FlatRecSharedNF FlatBicoconeRelationNF.

Local Open Scope path_scope.

Local Lemma sandwich_ap_square_nf {Z : Type} {a b c d : Z}
  (l : a = b) (r : c = d) (h : b = d)
  : PathSquare l r ((l @ h) @ r^) h.
Proof. destruct r, h, l; exact sq_id. Defined.

Local Definition unit_sandwich_nf {Z : Type} {a b : Z} (h : a = b)
  : h = (1 @ h) @ 1^ := (concat_p1 (1 @ h) @ concat_1p h)^.

Local Lemma congr_normalized_square_nf {Z : Type} {a00 a10 a01 a11 : Z}
  {l l' ll ll' : a00 = a10} {r r' rr rr' : a01 = a11}
  {t t' : a00 = a01} {b b' : a10 = a11}
  (cl : ll = ll') (cr : rr = rr') (ct : t = t') (cb : b = b')
  (recl : l = ll) (recr : r = rr) (recl' : l' = ll') (recr' : r' = rr')
  (s : PathSquare ll rr t b) (s' : PathSquare ll' rr' t' b')
  (same : sq_GGGG cl cr ct cb s = s')
  : sq_GGcc (ct @ unit_sandwich_nf t') (cb @ unit_sandwich_nf b')
      (sq_tr (sq_GGcc recl^ recr^ s))
    = sq_concat_v (sq_concat_v (sq_1G (recl @ cl @ recl'^))
          (sq_tr (sq_GGcc recl'^ recr'^ s')))
        (sq_flip_v (sq_1G (recr @ cr @ recr'^))).
Proof.
  destruct cl, cr, ct, cb.
  change (s = s') in same; destruct same.
  destruct recl, recr, recl', recr'.
  revert s; destruct l', t, b; intro s.
  change (idpath a00 = idpath a00 @ r') in s; revert s.
  equiv_intro (equiv_p1_1q (p:=idpath a00) (q:=r')) s.
  revert r' s; apply paths_ind; reflexivity.
Defined.

Section CongruenceColumnsNF.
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

  Context {Z : Type}
    (l00 : A00 -> Z) (r04 : A04 -> Z) (l40 : A40 -> Z) (r44 : A44 -> Z).
  Local Definition square_family_nf
    (l : l00 o f10 == l40 o f30) (r : r04 o f14 == r44 o f34)
    (t : l00 o f01 == r04 o f03) (b : l40 o f41 == r44 o f43)
    := forall a : A22, PathSquare
      (ap l00 (H11 a) @ l (f21 a) @ (ap l40 (H31 a))^)
      (ap r04 (H13 a) @ r (f23 a) @ (ap r44 (H33 a))^)
      (t (f12 a)) (b (f32 a)).
  Context (l L : l00 o f10 == l40 o f30) (r R : r04 o f14 == r44 o f34)
    (t T : l00 o f01 == r04 o f03) (b B : l40 o f41 == r44 o f43)
    (s : square_family_nf l r t b)
    (S : square_family_nf L R T B)
    (cl : l == L) (cr : r == R) (ct : t == T) (cb : b == B)
    (cs : forall a : A22,
       sq_GGGG (concat2 (concat2 1 (cl (f21 a))) 1)
               (concat2 (concat2 1 (cr (f23 a))) 1)
               (ct (f12 a)) (cb (f32 a)) (s a) = S a).

  Local Definition d : normalized_bicocone H11 H13 H31 H33 l00 r04 l40 r44
    := (l;r;t;b;s).
  Local Definition D : normalized_bicocone H11 H13 H31 H33 l00 r04 l40 r44
    := (L;R;T;B;S).
  Local Definition g0 := decode_columns_glue_nf H11 H13 H31 H33 d.
  Local Definition g1 := decode_columns_glue_nf H11 H13 H31 H33 D.
  Local Definition hl := flat_rec_homotopy_nf l00 l40 l L cl.
  Local Definition hr := flat_rec_homotopy_nf r04 r44 r R cr.
  Local Definition sandwich (a : Pushout f12 f32)
    := hl (left a) @ g1 a @ (hr (right a))^.
  Local Definition local_t (a : A02) : g0 (pushl a) = sandwich (pushl a)
    := ct a @ unit_sandwich_nf (T a).
  Local Definition local_b (a : A42) : g0 (pushr a) = sandwich (pushr a)
    := cb a @ unit_sandwich_nf (B a).

  Local Lemma central_cong_nf (a : A22)
    : sq_GGcc (local_t (f12 a)) (local_b (f32 a)) (homotopy_square_nf g0 (pglue a))
      = homotopy_square_nf sandwich (pglue a).
  Proof.
    unfold g0, decode_columns_glue_nf.
    rewrite pushout_homotopy_extend_square_beta_nf.
    symmetry.
    unfold sandwich.
    rewrite !homotopy_square_vconcat_nf, homotopy_square_vinverse_nf.
    rewrite (column_flat_rec_side_square_nf l00 l40 l L cl f21 f01 f41 H11 H31 a).
    rewrite (column_flat_rec_side_square_nf r04 r44 r R cr f23 f03 f43 H13 H33 a).
    unfold g1, decode_columns_glue_nf.
    rewrite pushout_homotopy_extend_square_beta_nf.
    symmetry.
    exact (congr_normalized_square_nf _ _ _ _
      (DirectNoFunext.rec_glue f21 f01 f41 H11 H31 l00 l40 l a)
      (DirectNoFunext.rec_glue f23 f03 f43 H13 H33 r04 r44 r a)
      (DirectNoFunext.rec_glue f21 f01 f41 H11 H31 l00 l40 L a)
      (DirectNoFunext.rec_glue f23 f03 f43 H13 H33 r04 r44 R a)
      (s a) (S a) (cs a)).
  Defined.

  Definition decode_columns_nf_cong :
      decode_columns_nf H11 H13 H31 H33 d == decode_columns_nf H11 H13 H31 H33 D.
  Proof.
    apply (pushout_rec_homotopy_nf _ _ _ _ g0 g1 hl hr).
    intro a.
    exact (sq_ccGc
      (pushout_2homotopy_nf g0 sandwich local_t local_b central_cong_nf a)^
      (sandwich_ap_square_nf (hl (left a)) (hr (right a)) (g1 a))).
  Defined.
End CongruenceColumnsNF.

Section DecodeFlatRelation.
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

  Context {Z : Type}
    (m00 : A00 -> Z) (m04 : A04 -> Z) (m40 : A40 -> Z) (m44 : A44 -> Z).

    Local Notation FlatBicoconeNF := (normalized_bicocone H11 H13 H31 H33 m00 m04 m40 m44).
  Definition decode_flat_rel_nf {d d' : FlatBicoconeNF}
    (e : FlatRelNF H11 H13 H31 H33 m00 m04 m40 m44 d d')
    : decode_columns_nf H11 H13 H31 H33 d
      == decode_columns_nf H11 H13 H31 H33 d'.
  Proof.
    exact (decode_columns_nf_cong H11 H13 H31 H33 m00 m04 m40 m44
       d.1 d'.1 d.2.1 d'.2.1 d.2.2.1 d'.2.2.1 d.2.2.2.1 d'.2.2.2.1
       d.2.2.2.2 d'.2.2.2.2 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2).
  Defined.

End DecodeFlatRelation.
End DecodeCongNF.

Module TransposeFlatNF.
Import PathSquareOrdinary.
Import DirectNoFunext FlatBicoconeRelationNF.

Local Open Scope path_scope.

(** All four commutativity witnesses have the same orientation.  Reading
    them in the other direction uses exactly one inversion. *)
Local Definition oriented_path {X : Type} (rev : Bool) (x y : X) : Type :=
  if rev then y = x else x = y.

Local Definition oriented_forward {X : Type} {x y : X} (rev : Bool)
  : oriented_path rev x y -> x = y.
Proof. destruct rev; [exact inverse | exact idmap]. Defined.

Local Definition oriented_backward {X : Type} {x y : X} (rev : Bool)
  : oriented_path rev x y -> y = x.
Proof. destruct rev; [exact idmap | exact inverse]. Defined.

Section DirectedFlatComparison.
  Context {A00 A02 A04 A20 A22 A24 A40 A42 A44 : Type}
    {f01 : A02 -> A00} {f03 : A02 -> A04}
    {f10 : A20 -> A00} {f12 : A22 -> A02} {f14 : A24 -> A04}
    {f21 : A22 -> A20} {f23 : A22 -> A24}
    {f30 : A20 -> A40} {f32 : A22 -> A42} {f34 : A24 -> A44}
    {f41 : A42 -> A40} {f43 : A42 -> A44}.

  Context (rev : Bool)
    (H11 : forall a, oriented_path rev (f01 (f12 a)) (f10 (f21 a)))
    (H13 : forall a, oriented_path rev (f03 (f12 a)) (f14 (f23 a)))
    (H31 : forall a, oriented_path rev (f41 (f32 a)) (f30 (f21 a)))
    (H33 : forall a, oriented_path rev (f43 (f32 a)) (f34 (f23 a))).

  Let K11 : f01 o f12 == f10 o f21 := fun a => oriented_forward rev (H11 a).
  Let K13 : f03 o f12 == f14 o f23 := fun a => oriented_forward rev (H13 a).
  Let K31 : f41 o f32 == f30 o f21 := fun a => oriented_forward rev (H31 a).
  Let K33 : f43 o f32 == f34 o f23 := fun a => oriented_forward rev (H33 a).
  Let J11 : f10 o f21 == f01 o f12 := fun a => oriented_backward rev (H11 a).
  Let J13 : f30 o f21 == f41 o f32 := fun a => oriented_backward rev (H31 a).
  Let J31 : f14 o f23 == f03 o f12 := fun a => oriented_backward rev (H13 a).
  Let J33 : f34 o f23 == f43 o f32 := fun a => oriented_backward rev (H33 a).

  Definition directed_flat_transpose {Z : Type}
    (m00 : A00 -> Z) (m04 : A04 -> Z) (m40 : A40 -> Z) (m44 : A44 -> Z)
    (d : normalized_bicocone K11 K13 K31 K33 m00 m04 m40 m44)
    : normalized_bicocone J11 J13 J31 J33 m00 m40 m04 m44.
  Proof.
    refine (d.2.2.1; d.2.2.2.1; d.1; d.2.1; _).
    intro a; destruct rev.
    - exact ((DirectNoFunext.bc_source_transpose m00 m40 m04 m44
        (H11 a) (H31 a) (H13 a) (H33 a)
        (d.2.2.1 (f12 a)) (d.2.2.2.1 (f32 a)) (d.1 (f21 a)) (d.2.1 (f23 a)))^-1
        (d.2.2.2.2 a)).
    - exact (DirectNoFunext.bc_source_transpose m00 m04 m40 m44
        (H11 a) (H13 a) (H31 a) (H33 a)
        (d.1 (f21 a)) (d.2.1 (f23 a)) (d.2.2.1 (f12 a)) (d.2.2.2.1 (f32 a))
        (d.2.2.2.2 a)).
  Defined.

  Let left := functor_pushout f21 f01 f41 K11 K31.
  Let right := functor_pushout f23 f03 f43 K13 K33.
  Let top := functor_pushout f12 f10 f14 J11 J31.
  Let bot := functor_pushout f32 f30 f34 J13 J33.

  (** A map out of the column pushout induces a map out of the row
      pushout.  Transposing the grid and reading the same witnesses in
      the opposite direction gives the other action. *)
  Definition directed_bicocone_action (Z : Type)
    (u : Pushout left right -> Z) : Pushout top bot -> Z
    := decode_columns_nf J11 J13 J31 J33
      (directed_flat_transpose (u o pushl o pushl) (u o pushr o pushl)
        (u o pushl o pushr) (u o pushr o pushr)
        (encode_columns_nf K11 K13 K31 K33 Z u)).
End DirectedFlatComparison.

Section FlatOperationsNF.
  Context {A00 A02 A04 A20 A22 A24 A40 A42 A44 : Type}
    {f01 : A02 -> A00} {f03 : A02 -> A04}
    {f10 : A20 -> A00} {f12 : A22 -> A02} {f14 : A24 -> A04}
    {f21 : A22 -> A20} {f23 : A22 -> A24}
    {f30 : A20 -> A40} {f32 : A22 -> A42} {f34 : A24 -> A44}
    {f41 : A42 -> A40} {f43 : A42 -> A44}
    (H11 : f01 o f12 == f10 o f21) (H13 : f03 o f12 == f14 o f23)
    (H31 : f41 o f32 == f30 o f21) (H33 : f43 o f32 == f34 o f23).

  Context {Z : Type}
    (m00 : A00 -> Z) (m04 : A04 -> Z) (m40 : A40 -> Z) (m44 : A44 -> Z).
  Let cdata := normalized_bicocone H11 H13 H31 H33 m00 m04 m40 m44.
  Let rdata := normalized_bicocone
    (fun a => (H11 a)^) (fun a => (H31 a)^) (fun a => (H13 a)^) (fun a => (H33 a)^)
    m00 m40 m04 m44.
  Local Definition rel_col := FlatRelNF H11 H13 H31 H33 m00 m04 m40 m44.
  Local Definition rel_row := FlatRelNF
    (fun a => (H11 a)^) (fun a => (H31 a)^) (fun a => (H13 a)^) (fun a => (H33 a)^)
    m00 m40 m04 m44.

  Definition trans_flat_nf (d : cdata) : rdata
    := @directed_flat_transpose A00 A02 A04 A20 A22 A24 A40 A42 A44
      f01 f03 f10 f12 f14 f21 f23 f30 f32 f34 f41 f43
      false H11 H13 H31 H33 Z m00 m04 m40 m44 d.

  Definition trans_flat_inv_nf (d : rdata) : cdata
    := @directed_flat_transpose A00 A20 A40 A02 A22 A42 A04 A24 A44
      f10 f30 f01 f21 f41 f12 f32 f03 f23 f43 f14 f34
      true H11 H31 H13 H33 Z m00 m40 m04 m44 d.

  Local Lemma marked_trans_square_nf (a : A22)
    {l l' : m00 (f10 (f21 a)) = m40 (f30 (f21 a))}
    {r r' : m04 (f14 (f23 a)) = m44 (f34 (f23 a))}
    {t t' : m00 (f01 (f12 a)) = m04 (f03 (f12 a))}
    {b b' : m40 (f41 (f32 a)) = m44 (f43 (f32 a))}
    (el : l = l') (er : r = r') (et : t = t') (eb : b = b')
    (s : PathSquare (ap m00 (H11 a) @ l @ (ap m40 (H31 a))^)
         (ap m04 (H13 a) @ r @ (ap m44 (H33 a))^) t b)
    : sq_GGGG (concat2 (concat2 1 et) 1) (concat2 (concat2 1 eb) 1) el er
        (DirectNoFunext.bc_source_transpose m00 m04 m40 m44
          (H11 a) (H13 a) (H31 a) (H33 a) l r t b s) =
      DirectNoFunext.bc_source_transpose m00 m04 m40 m44
         (H11 a) (H13 a) (H31 a) (H33 a) l' r' t' b'
         (sq_GGGG (concat2 (concat2 1 el) 1) (concat2 (concat2 1 er) 1) et eb s).
  Proof. destruct el, er, et, eb; reflexivity. Defined.

  Local Lemma marked_trans_square_inv_nf (a : A22)
    {l l' : m00 (f10 (f21 a)) = m40 (f30 (f21 a))}
    {r r' : m04 (f14 (f23 a)) = m44 (f34 (f23 a))}
    {t t' : m00 (f01 (f12 a)) = m04 (f03 (f12 a))}
    {b b' : m40 (f41 (f32 a)) = m44 (f43 (f32 a))}
    (el : l = l') (er : r = r') (et : t = t') (eb : b = b')
    (s : PathSquare (ap m00 (H11 a)^ @ t @ (ap m04 (H13 a)^)^)
         (ap m40 (H31 a)^ @ b @ (ap m44 (H33 a)^)^) l r)
    : sq_GGGG (concat2 (concat2 1 el) 1) (concat2 (concat2 1 er) 1) et eb
        ((DirectNoFunext.bc_source_transpose m00 m04 m40 m44
          (H11 a) (H13 a) (H31 a) (H33 a) l r t b)^-1 s) =
      (DirectNoFunext.bc_source_transpose m00 m04 m40 m44
         (H11 a) (H13 a) (H31 a) (H33 a) l' r' t' b')^-1
         (sq_GGGG (concat2 (concat2 1 et) 1) (concat2 (concat2 1 eb) 1) el er s).
  Proof. destruct el, er, et, eb; reflexivity. Defined.

  Definition trans_flat_respects_nf {d d' : cdata} (e : rel_col d d')
    : rel_row (trans_flat_nf d) (trans_flat_nf d').
  Proof.
    snrefine (e.2.2.1; e.2.2.2.1; e.1; e.2.1; _).
    intro a.
    refine (marked_trans_square_nf a (e.1 (f21 a)) (e.2.1 (f23 a))
      (e.2.2.1 (f12 a)) (e.2.2.2.1 (f32 a)) (d.2.2.2.2 a) @ _).
    exact (ap _ (e.2.2.2.2 a)).
  Defined.

  Definition trans_flat_inv_respects_nf {d d' : rdata} (e : rel_row d d')
    : rel_col (trans_flat_inv_nf d) (trans_flat_inv_nf d').
  Proof.
    snrefine (e.2.2.1; e.2.2.2.1; e.1; e.2.1; _).
    intro a.
    refine (marked_trans_square_inv_nf a (e.2.2.1 (f21 a)) (e.2.2.2.1 (f23 a))
      (e.1 (f12 a)) (e.2.1 (f32 a)) (d.2.2.2.2 a) @ _).
    exact (ap _ (e.2.2.2.2 a)).
  Defined.

  Definition trans_flat_section_nf (d : cdata)
    : rel_col (trans_flat_inv_nf (trans_flat_nf d)) d.
  Proof.
    snrefine ((fun _ => 1); (fun _ => 1); (fun _ => 1); (fun _ => 1); _).
    intro a.
    exact (eissect (DirectNoFunext.bc_source_transpose m00 m04 m40 m44
           (H11 a) (H13 a) (H31 a) (H33 a)
           (d.1 (f21 a)) (d.2.1 (f23 a)) (d.2.2.1 (f12 a)) (d.2.2.2.1 (f32 a)))
            (d.2.2.2.2 a)).
  Defined.

  Definition trans_flat_retract_nf (d : rdata)
    : rel_row (trans_flat_nf (trans_flat_inv_nf d)) d.
  Proof.
    snrefine ((fun _ => 1); (fun _ => 1); (fun _ => 1); (fun _ => 1); _).
    intro a.
    exact (eisretr (DirectNoFunext.bc_source_transpose m00 m04 m40 m44
           (H11 a) (H13 a) (H31 a) (H33 a)
           (d.2.2.1 (f21 a)) (d.2.2.2.1 (f23 a)) (d.1 (f12 a)) (d.2.1 (f32 a)))
            (d.2.2.2.2 a)).
  Defined.
End FlatOperationsNF.
End TransposeFlatNF.

Module PostcomposeFlatNF.
Import PathSquareOrdinary.
Import DirectNoFunext FlatBicoconeRelationNF TransposeFlatNF.

Local Open Scope path_scope.

Local Lemma inverse_equiv_square_nf {A B A' B' : Type}
  (e : A <~> B) (e' : A' <~> B') (f : A -> A') (g : B -> B')
  (nat : forall a, e' (f a) = g (e a)) (b : B)
  : e'^-1 (g b) = f (e^-1 b).
Proof.
  apply (equiv_inj e').
  exact (eisretr e' _ @ (ap g (eisretr e b))^ @ (nat (e^-1 b))^).
Defined.

Section FlatPostcomposeNF.
  Context {A00 A02 A04 A20 A22 A24 A40 A42 A44 : Type}
    {f01 : A02 -> A00} {f03 : A02 -> A04}
    {f10 : A20 -> A00} {f12 : A22 -> A02} {f14 : A24 -> A04}
    {f21 : A22 -> A20} {f23 : A22 -> A24}
    {f30 : A20 -> A40} {f32 : A22 -> A42} {f34 : A24 -> A44}
    {f41 : A42 -> A40} {f43 : A42 -> A44}
    (H11 : f01 o f12 == f10 o f21) (H13 : f03 o f12 == f14 o f23)
    (H31 : f41 o f32 == f30 o f21) (H33 : f43 o f32 == f34 o f23).

  Context {Z : Type}
    (m00 : A00 -> Z) (m04 : A04 -> Z) (m40 : A40 -> Z) (m44 : A44 -> Z).
  Let cdata := normalized_bicocone H11 H13 H31 H33 m00 m04 m40 m44.
  Let rdata := normalized_bicocone
    (fun a => (H11 a)^) (fun a => (H31 a)^) (fun a => (H13 a)^) (fun a => (H33 a)^)
    m00 m40 m04 m44.
  Local Definition rel_col := FlatRelNF H11 H13 H31 H33 m00 m04 m40 m44.
  Context {W : Type} (k : Z -> W).

  Local Definition kw00 := k o m00.
  Local Definition kw04 := k o m04.
  Local Definition kw40 := k o m40.
  Local Definition kw44 := k o m44.

  Definition post_flat_nf (d : cdata) := DirectNoFunext.postcompose_bicocone H11 H13 H31 H33 k d.
  Local Definition post_flat_rows_nf (d : rdata)
    := DirectNoFunext.postcompose_bicocone _ _ _ _ k d.

  Local Lemma marked_post_square_nf (a : A22)
    {l l' : m00 (f10 (f21 a)) = m40 (f30 (f21 a))}
    {r r' : m04 (f14 (f23 a)) = m44 (f34 (f23 a))}
    {t t' : m00 (f01 (f12 a)) = m04 (f03 (f12 a))}
    {b b' : m40 (f41 (f32 a)) = m44 (f43 (f32 a))}
    (el : l = l') (er : r = r') (et : t = t') (eb : b = b')
    (s : PathSquare (ap m00 (H11 a) @ l @ (ap m40 (H31 a))^)
         (ap m04 (H13 a) @ r @ (ap m44 (H33 a))^) t b)
    : sq_GGGG (concat2 (concat2 1 (ap (ap k) el)) 1)
        (concat2 (concat2 1 (ap (ap k) er)) 1) (ap (ap k) et) (ap (ap k) eb)
        (DirectNoFunext.bc_source_postcompose m00 m04 m40 m44
          (H11 a) (H13 a) (H31 a) (H33 a) l r t b k s) =
      DirectNoFunext.bc_source_postcompose m00 m04 m40 m44
         (H11 a) (H13 a) (H31 a) (H33 a) l' r' t' b' k
         (sq_GGGG (concat2 (concat2 1 el) 1) (concat2 (concat2 1 er) 1) et eb s).
  Proof. destruct el, er, et, eb; reflexivity. Defined.

  Definition post_flat_respects_nf {d d' : cdata} (e : rel_col d d')
    : FlatRelNF H11 H13 H31 H33 kw00 kw04 kw40 kw44 (post_flat_nf d) (post_flat_nf d').
  Proof.
    snrefine ((fun a => ap (ap k) (e.1 a)); (fun a => ap (ap k) (e.2.1 a));
       (fun a => ap (ap k) (e.2.2.1 a)); (fun a => ap (ap k) (e.2.2.2.1 a)); _).
    intro a.
    refine (marked_post_square_nf a (e.1 (f21 a)) (e.2.1 (f23 a))
      (e.2.2.1 (f12 a)) (e.2.2.2.1 (f32 a)) (d.2.2.2.2 a) @ _).
    exact (ap _ (e.2.2.2.2 a)).
  Defined.

  Definition trans_flat_natural_nf (d : cdata)
    : FlatRelNF (fun a => (H11 a)^) (fun a => (H31 a)^)
        (fun a => (H13 a)^) (fun a => (H33 a)^) kw00 kw40 kw04 kw44
        (trans_flat_nf H11 H13 H31 H33 kw00 kw04 kw40 kw44 (post_flat_nf d))
        (post_flat_rows_nf (trans_flat_nf H11 H13 H31 H33 m00 m04 m40 m44 d)).
  Proof.
    snrefine ((fun _ => 1); (fun _ => 1); (fun _ => 1); (fun _ => 1); _).
    intro a.
    exact (DirectNoFunext.bc_source_transpose_postcompose k m00 m04 m40 m44
      (H11 a) (H13 a) (H31 a) (H33 a)
      (d.1 (f21 a)) (d.2.1 (f23 a)) (d.2.2.1 (f12 a)) (d.2.2.2.1 (f32 a)) (d.2.2.2.2 a)).
  Defined.

  Definition trans_flat_inv_natural_nf (d : rdata)
    : FlatRelNF H11 H13 H31 H33 kw00 kw04 kw40 kw44
        (trans_flat_inv_nf H11 H13 H31 H33 kw00 kw04 kw40 kw44 (post_flat_rows_nf d))
        (post_flat_nf (trans_flat_inv_nf H11 H13 H31 H33 m00 m04 m40 m44 d)).
  Proof.
    snrefine ((fun _ => 1); (fun _ => 1); (fun _ => 1); (fun _ => 1); _).
    intro a.
    snapply inverse_equiv_square_nf.
    exact (DirectNoFunext.bc_source_transpose_postcompose k m00 m04 m40 m44
      (H11 a) (H13 a) (H31 a) (H33 a)
      (d.2.2.1 (f21 a)) (d.2.2.2.1 (f23 a)) (d.1 (f12 a)) (d.2.1 (f32 a))).
  Defined.

End FlatPostcomposeNF.
End PostcomposeFlatNF.

Module EncodeNaturalDetached.
Import PathSquareOrdinary.
Import DirectNoFunext PointwiseRecursors HomotopySquareNF DecodeBetaNF FlatBicoconeRelationNF.

Local Open Scope path_scope.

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

Lemma sq_outer_normalization_postcompose
  {Z W : Type} (k : Z -> W)
  {a00 a10 a01 a11 : Z}
  {t : a00 = a10} {b : a01 = a11}
  {l l' : a00 = a01} {r r' : a10 = a11}
  (s : PathSquare t b l r) (el : l = l') (er : r = r')
  {lA lB lC : k a00 = k a01} {rA rB rC : k a10 = k a11}
  (hal : ap k l = lA) (har : ap k r = rA)
  (hbl : lA = lB) (hbr : rA = rB)
  (hcl : lB = lC) (hcr : rB = rC)
  (dl : ap k l' = lC) (dr : ap k r' = rC)
  (kl : (hal @ hbl) @ hcl = ap (ap k) el @ dl)
  (kr : (har @ hbr) @ hcr = ap (ap k) er @ dr)
  : sq_GGcc hcl hcr
      (sq_GGcc hbl hbr (sq_tr^-1 (sq_GGGG 1 1 hal har (sq_ap k s))))
    = sq_GGcc dl dr (sq_ap k (sq_GGcc el er (sq_tr^-1 s))).
Proof.
  destruct el, er, hal, har, hbl, hbr, hcl, hcr.
  assert (pl : 1 = dl) by exact (kl @ concat_1p dl).
  assert (pr : 1 = dr) by exact (kr @ concat_1p dr).
  destruct pl, pr.
  revert s; destruct t, l, r; intro s.
  change (idpath a00 = idpath a00 @ b) in s; revert s.
  equiv_intro (equiv_p1_1q (p:=idpath a00) (q:=b)) s.
  revert b s; apply paths_ind; reflexivity.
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

  Local Lemma cancel_outer_composite {X : Type} {x y z v w : X}
    (a : x = y) (b : x = z) (c : z = w) (d : y = v) (e : v = w)
    (h : b @ c = a @ d @ e)
    : (a^ @ b) @ c = d @ e.
  Proof.
    destruct a.
    exact (concat2 (concat_1p b) 1 @ h @ concat2 (concat_1p d) 1).
  Defined.

Lemma homotopy_square_postcompose_nf {X Z W : Type}
  (k : Z -> W) {u v : X -> Z} (h : u == v) {x y : X} (p : x = y)
  : homotopy_square_nf (fun a => ap k (h a)) p
    = sq_GGGG 1 1 (ap_compose u k p)^ (ap_compose v k p)^
         (sq_ap k (homotopy_square_nf h p)).
Proof.
  destruct p; rewrite !homotopy_square_refl_nf.
  exact (sq_ap_refl_h k (h x))^.
Defined.

Local Lemma encoded_square_change_nf {Z : Type} {a00 a10 a01 a11 : Z}
  {l l' l'' : a00 = a10} {r r' r'' : a01 = a11}
  {t t' : a00 = a01} {b b' : a10 = a11}
  (el : l = l') (er : r = r') (cl : l' = l'') (cr : r' = r'')
  (ct : t = t') (cb : b = b') (s : PathSquare t b l r)
  : sq_GGGG cl cr ct cb (sq_GGcc el er (sq_tr^-1 s)) =
      sq_GGcc cl cr (sq_GGcc el er (sq_tr^-1 (sq_GGcc ct cb s))).
Proof. destruct el, er, cl, cr, ct, cb; reflexivity. Defined.

Section EncodeNaturalNF.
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

  Context {Z W : Type} (k : Z -> W) (u : Pushout left right -> Z).

  Local Definition lu := u o pushl.
  Local Definition ru := u o pushr.
  Local Definition enc0 := encode_columns_nf H11 H13 H31 H33 W (k o u).
  Local Definition enc1 := DirectNoFunext.postcompose_bicocone H11 H13 H31 H33 k
     (encode_columns_nf H11 H13 H31 H33 Z u).

  Local Definition encl (a : A20) : enc0.1 a = enc1.1 a
    := ap_compose lu k (pglue a).
  Local Definition encr (a : A24) : enc0.2.1 a = enc1.2.1 a
    := ap_compose ru k (pglue a).
  Local Definition encmid (a : Pushout f12 f32) : ap (k o u) (pglue a) = ap k (ap u (pglue a))
    := ap_compose u k (pglue a).
  Local Definition enct (a : A02) : enc0.2.2.1 a = enc1.2.2.1 a
    := encmid (pushl a).
  Local Definition encb (a : A42) : enc0.2.2.2.1 a = enc1.2.2.2.1 a
    := encmid (pushr a).

  Lemma enc_flat_natural_nf
    : FlatRelNF H11 H13 H31 H33 (k o u o pushl o pushl) (k o u o pushr o pushl)
      (k o u o pushl o pushr) (k o u o pushr o pushr) enc0 enc1.
  Proof.
    snrefine (encl; encr; enct; encb; _).
    intro a.
    pose (raw := homotopy_square_nf (fun x => ap u (pglue x)) (pglue a)).
    change (sq_GGGG (concat2 (concat2 1 (encl (f21 a))) 1)
      (concat2 (concat2 1 (encr (f23 a))) 1) (enct (f12 a)) (encb (f32 a))
      (sq_GGcc (DirectNoFunext.column_map_glue f21 f01 f41 H11 H31 (k o lu) a)
        (DirectNoFunext.column_map_glue f23 f03 f43 H13 H33 (k o ru) a)
        (sq_tr^-1 (homotopy_square_nf (fun x => ap (k o u) (pglue x)) (pglue a)))) = enc1.2.2.2.2 a).
    rewrite encoded_square_change_nf.
    rewrite (homotopy_square_change_nf encmid (pglue a)).
    rewrite homotopy_square_postcompose_nf.
    match goal with |- ?lhs = _ => change (lhs = sq_GGcc
      (ap_split_target pushl pushr lu k (H11 a) (H31 a) (pglue (f21 a)))
      (ap_split_target pushl pushr ru k (H13 a) (H33 a) (pglue (f23 a)))
      (sq_ap k (sq_GGcc (DirectNoFunext.column_map_glue f21 f01 f41 H11 H31 lu a)
                        (DirectNoFunext.column_map_glue f23 f03 f43 H13 H33 ru a) (sq_tr^-1 raw)))) end.
    apply (sq_outer_normalization_postcompose k raw).
    - exact (cancel_outer_composite _ _ _ _ _
        (column_map_glue_postcompose f21 f01 f41 H11 H31 lu k a)).
    - exact (cancel_outer_composite _ _ _ _ _
        (column_map_glue_postcompose f23 f03 f43 H13 H33 ru k a)).
  Defined.
End EncodeNaturalNF.
End EncodeNaturalDetached.

Module EncodeFlatNoAlias.
Import PathSquareOrdinary.
Import DirectNoFunext PointwiseRecursors DecoderEtaFused DecodeBetaNF
  FlatBicoconeRelationNF TransposeFlatNF PostcomposeFlatNF EncodeNaturalDetached HomotopySquareNF EtaGlueSharedNF.

Local Open Scope path_scope.

Section EncFlatComparison.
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

  Definition m00_nf {Z : Type} (u : Pushout left right -> Z)
    : A00 -> Z := u o pushl o pushl.
  Definition m04_nf {Z : Type} (u : Pushout left right -> Z)
    : A04 -> Z := u o pushr o pushl.
  Definition m40_nf {Z : Type} (u : Pushout left right -> Z)
    : A40 -> Z := u o pushl o pushr.
  Definition m44_nf {Z : Type} (u : Pushout left right -> Z)
    : A44 -> Z := u o pushr o pushr.

  Definition enc_flat_nf {Z : Type} (u : Pushout left right -> Z)
    : normalized_bicocone H11 H13 H31 H33 (m00_nf u) (m04_nf u) (m40_nf u) (m44_nf u)
    := encode_columns_nf H11 H13 H31 H33 Z u.

  Definition dec_flat_nf {Z : Type} (m00 : A00 -> Z) (m04 : A04 -> Z)
    (m40 : A40 -> Z) (m44 : A44 -> Z)
    (d : normalized_bicocone H11 H13 H31 H33 m00 m04 m40 m44)
    : Pushout left right -> Z
    := decode_columns_nf H11 H13 H31 H33 d.

  Definition dec_flat_eta_nf {Z : Type} (u : Pushout left right -> Z)
    : dec_flat_nf (m00_nf u) (m04_nf u) (m40_nf u) (m44_nf u) (enc_flat_nf u) == u
   := decoder_eta_nf H11 H13 H31 H33 u.

End EncFlatComparison.
End EncodeFlatNoAlias.

End PushoutThreeByThreeProof.

Import PushoutThreeByThreeProof.
Import PathSquareOrdinary.
Import DirectNoFunext FlatBicoconeRelationNF TransposeFlatNF PostcomposeFlatNF
  EncodeFlatNoAlias DecodeBetaNF DecodeCongNF EncodeNaturalDetached DecoderEtaFused.

Local Open Scope path_scope.

Local Definition hom_compose_nf {A B : Type} {u v w : A -> B}
  (p : u == v) (q : v == w) : u == w := fun a => p a @ q a.

Section FullPointwiseThreeByThree.
  Context {A00 A02 A04 A20 A22 A24 A40 A42 A44 : Type}
    {f01 : A02 -> A00} {f03 : A02 -> A04}
    {f10 : A20 -> A00} {f12 : A22 -> A02} {f14 : A24 -> A04}
    {f21 : A22 -> A20} {f23 : A22 -> A24}
    {f30 : A20 -> A40} {f32 : A22 -> A42} {f34 : A24 -> A44}
    {f41 : A42 -> A40} {f43 : A42 -> A44}
    (H11 : f01 o f12 == f10 o f21) (H13 : f03 o f12 == f14 o f23)
    (H31 : f41 o f32 == f30 o f21) (H33 : f43 o f32 == f34 o f23).

  Let J11 := fun a => (H11 a)^.
  Let J13 := fun a => (H31 a)^.
  Let J31 := fun a => (H13 a)^.
  Let J33 := fun a => (H33 a)^.
  Let left := functor_pushout f21 f01 f41 H11 H31.
  Let right := functor_pushout f23 f03 f43 H13 H33.
  Let top := functor_pushout f12 f10 f14 J11 J31.
  Let bot := functor_pushout f32 f30 f34 J13 J33.
  Let R := Pushout top bot.
  Let C := Pushout left right.

  Local Definition C00 {Z : Type} (u : C -> Z) := m00_nf H11 H13 H31 H33 u.
  Local Definition C04 {Z : Type} (u : C -> Z) := m04_nf H11 H13 H31 H33 u.
  Local Definition C40 {Z : Type} (u : C -> Z) := m40_nf H11 H13 H31 H33 u.
  Local Definition C44 {Z : Type} (u : C -> Z) := m44_nf H11 H13 H31 H33 u.
  (* The subscripts here are the original grid positions, not the transposed positions. *)
  Local Definition R00 {Z : Type} (u : R -> Z) := m00_nf J11 J13 J31 J33 u.
  Local Definition R40 {Z : Type} (u : R -> Z) := m04_nf J11 J13 J31 J33 u.
  Local Definition R04 {Z : Type} (u : R -> Z) := m40_nf J11 J13 J31 J33 u.
  Local Definition R44 {Z : Type} (u : R -> Z) := m44_nf J11 J13 J31 J33 u.

  Local Definition Fdata {Z : Type} (u : C -> Z)
    := trans_flat_nf H11 H13 H31 H33 (C00 u) (C04 u) (C40 u) (C44 u)
         (enc_flat_nf H11 H13 H31 H33 u).
  Local Definition Gdata {Z : Type} (u : R -> Z)
    := trans_flat_inv_nf H11 H13 H31 H33 (R00 u) (R04 u) (R40 u) (R44 u)
         (enc_flat_nf J11 J13 J31 J33 u).
  Local Definition F (Z : Type) (u : C -> Z) : R -> Z
    := @directed_bicocone_action A00 A02 A04 A20 A22 A24 A40 A42 A44
      f01 f03 f10 f12 f14 f21 f23 f30 f32 f34 f41 f43
      false H11 H13 H31 H33 Z u.
  Local Definition G (Z : Type) (u : R -> Z) : C -> Z
    := @directed_bicocone_action A00 A20 A40 A02 A22 A42 A04 A24 A44
      f10 f30 f01 f21 f41 f12 f32 f03 f23 f43 f14 f34
      true H11 H31 H13 H33 Z u.

  Definition pointwise_F_natural_nf (Z W : Type) (k : Z -> W) (u : C -> Z)
    : F W (k o u) == k o F Z u.
  Proof.
    refine (hom_compose_nf _ (dec_flat_eta_nf J11 J13 J31 J33 (k o F Z u))).
    apply (decode_flat_rel_nf J11 J13 J31 J33 (C00 (k o u)) (C40 (k o u))
       (C04 (k o u)) (C44 (k o u))).
    refine (fl_rel_comp_nf J11 J13 J31 J33 (C00 (k o u)) (C40 (k o u)) (C04 (k o u)) (C44 (k o u)) _ _).
    - exact (trans_flat_respects_nf H11 H13 H31 H33 (C00 (k o u)) (C04 (k o u))
        (C40 (k o u)) (C44 (k o u)) (enc_flat_natural_nf H11 H13 H31 H33 k u)).
    - refine (fl_rel_comp_nf J11 J13 J31 J33 (C00 (k o u)) (C40 (k o u)) (C04 (k o u)) (C44 (k o u)) _ _).
      + exact (trans_flat_natural_nf H11 H13 H31 H33 (C00 u) (C04 u) (C40 u) (C44 u)
          k (enc_flat_nf H11 H13 H31 H33 u)).
      + refine (fl_rel_inv_nf J11 J13 J31 J33 (C00 (k o u)) (C40 (k o u)) (C04 (k o u)) (C44 (k o u)) _).
        refine (fl_rel_comp_nf J11 J13 J31 J33 (C00 (k o u)) (C40 (k o u)) (C04 (k o u)) (C44 (k o u)) _ _).
        * exact (enc_flat_natural_nf J11 J13 J31 J33 k (F Z u)).
        * exact (post_flat_respects_nf J11 J13 J31 J33 (C00 u) (C40 u) (C04 u) (C44 u)
            k (enc_flat_beta_nf J11 J13 J31 J33 (Fdata u))).
  Defined.

  Definition pointwise_G_natural_nf (Z W : Type) (k : Z -> W) (u : R -> Z)
    : G W (k o u) == k o G Z u.
  Proof.
    refine (hom_compose_nf _ (dec_flat_eta_nf H11 H13 H31 H33 (k o G Z u))).
    apply (decode_flat_rel_nf H11 H13 H31 H33 (R00 (k o u)) (R04 (k o u))
       (R40 (k o u)) (R44 (k o u))).
    refine (fl_rel_comp_nf H11 H13 H31 H33 (R00 (k o u)) (R04 (k o u)) (R40 (k o u)) (R44 (k o u)) _ _).
    - exact (trans_flat_inv_respects_nf H11 H13 H31 H33 (R00 (k o u)) (R04 (k o u))
        (R40 (k o u)) (R44 (k o u)) (enc_flat_natural_nf J11 J13 J31 J33 k u)).
    - refine (fl_rel_comp_nf H11 H13 H31 H33 (R00 (k o u)) (R04 (k o u)) (R40 (k o u)) (R44 (k o u)) _ _).
      + exact (trans_flat_inv_natural_nf H11 H13 H31 H33 (R00 u) (R04 u) (R40 u) (R44 u)
          k (enc_flat_nf J11 J13 J31 J33 u)).
      + refine (fl_rel_inv_nf H11 H13 H31 H33 (R00 (k o u)) (R04 (k o u)) (R40 (k o u)) (R44 (k o u)) _).
        refine (fl_rel_comp_nf H11 H13 H31 H33 (R00 (k o u)) (R04 (k o u)) (R40 (k o u)) (R44 (k o u)) _ _).
        * exact (enc_flat_natural_nf H11 H13 H31 H33 k (G Z u)).
        * exact (post_flat_respects_nf H11 H13 H31 H33 (R00 u) (R04 u) (R40 u) (R44 u)
            k (enc_flat_beta_nf H11 H13 H31 H33 (Gdata u))).
  Defined.

  Lemma pointwise_FG_nf (Z : Type) (u : R -> Z) : F Z (G Z u) == u.
  Proof.
    refine (hom_compose_nf _ (dec_flat_eta_nf J11 J13 J31 J33 u)).
    apply (decode_flat_rel_nf J11 J13 J31 J33 (R00 u) (R40 u) (R04 u) (R44 u)).
    refine (fl_rel_comp_nf J11 J13 J31 J33 (R00 u) (R40 u) (R04 u) (R44 u) _ _).
    - exact (trans_flat_respects_nf H11 H13 H31 H33 (R00 u) (R04 u) (R40 u) (R44 u)
        (enc_flat_beta_nf H11 H13 H31 H33 (Gdata u))).
    - exact (trans_flat_retract_nf H11 H13 H31 H33 (R00 u) (R04 u) (R40 u) (R44 u)
        (enc_flat_nf J11 J13 J31 J33 u)).
  Defined.

  Lemma pointwise_GF_nf (Z : Type) (u : C -> Z) : G Z (F Z u) == u.
  Proof.
    refine (hom_compose_nf _ (dec_flat_eta_nf H11 H13 H31 H33 u)).
    apply (decode_flat_rel_nf H11 H13 H31 H33 (C00 u) (C04 u) (C40 u) (C44 u)).
    refine (fl_rel_comp_nf H11 H13 H31 H33 (C00 u) (C04 u) (C40 u) (C44 u) _ _).
    - exact (trans_flat_inv_respects_nf H11 H13 H31 H33 (C00 u) (C04 u) (C40 u) (C44 u)
        (enc_flat_beta_nf J11 J13 J31 J33 (Fdata u))).
    - exact (trans_flat_section_nf H11 H13 H31 H33 (C00 u) (C04 u) (C40 u) (C44 u)
        (enc_flat_nf H11 H13 H31 H33 u)).
  Defined.

  Definition equiv_pushout_three_by_three : R <~> C.
  Proof.
    refine (equiv_adjointify (F C idmap) (G R idmap) _ _).
    - intro c.
      exact ((pointwise_G_natural_nf R C (F C idmap) idmap c)^
        @ pointwise_GF_nf C idmap c).
    - intro r.
      exact ((pointwise_F_natural_nf C R (G R idmap) idmap r)^
        @ pointwise_FG_nf R idmap r).
  Defined.

End FullPointwiseThreeByThree.
