From HoTT Require Import Basics Types.Paths Tactics.
From HoTT.Homotopy.Join Require Import Core TriJoin TetraJoin
  TetraJoinGrouping JoinAssoc JoinCycle.
From HoTT.WildCat Require Import Core Universe ZeroGroupoid FunctorCat
  Yoneda.

(** * The octagon for the join cycle *)

(** In [MonoidalCycleConstruction.v], cycling the last factor to the front and then swapping it with the remaining pair gives an associator. The octagon is the four-factor coherence used by [pentagon_cycle] to prove its pentagon. In [JoinMonoidal.v] we transfer this pentagon to [join_associator].

In [JoinCycle.v] we define the cycle by recursion, independently of associativity. Here we compare the two routes around the octagon on tetrahedral recursion data. *)

(** ** Cycling the inner triple of a tetrajoin *)

Definition tetrajoinrecdata_id_cycle {A B C D P : Type}
  (f : TetraJoinRecData A B C D P) : TetraJoinRecData A C D B P.
Proof.
  snapply (Build_TetraJoinRecData (tj1 f) (tj3 f) (tj4 f) (tj2 f)
    (tj13 f) (tj14 f) (tj12 f) (tj34 f)
    (fun c b => (tj23 f b c)^) (fun d b => (tj24 f b d)^)).
  - exact (tj134 f).
  - intros a c b; cbn beta; exact (moveR_pV _ _ _ (tj123 f a b c)^).
  - intros a d b; cbn beta; exact (moveR_pV _ _ _ (tj124 f a b d)^).
  - intros c d b; cbn beta.
    exact (moveR_pV _ _ _ (moveL_Vp _ _ _ (tj234 f b c d))).
  - intros a c d b; cbn beta.
    by tetrahedron_ind f a b c d.
Defined.

Instance is0functor_tetrajoinrecdata_id_cycle (A B C D P : Type)
  : Is0Functor (@tetrajoinrecdata_id_cycle A B C D P).
Proof.
  constructor; intros f g p.
  snapply Build_TetraJoinRecPath.
  - exact (th1 p).
  - exact (th3 p).
  - exact (th4 p).
  - exact (th2 p).
  - exact (th13 p).
  - exact (th14 p).
  - exact (th12 p).
  - exact (th34 p).
  - intros c b; cbn beta.
    tetrajoin_edge_square_ind g p _X_ b c _X_; cbn beta.
    apply concat_p1_1p.
  - intros d b; cbn beta.
    tetrajoin_edge_square_ind g p _X_ b _X_ d; cbn beta.
    apply concat_p1_1p.
  - exact (th134 p).
  - intros a c b; cbn beta.
    tetrajoin_face_prism_ind g p a b c _X_; cbn beta.
    by tetrajoin_face_ind f a b c _X_.
  - intros a d b; cbn beta.
    tetrajoin_face_prism_ind g p a b _X_ d; cbn beta.
    by tetrajoin_face_ind f a b _X_ d.
  - intros c d b; cbn beta.
    tetrajoin_face_prism_ind g p _X_ b c d; cbn beta.
    by tetrajoin_face_ind f _X_ b c d.
  - intros a c d b; cbn beta.
    tetrajoin_prism_ind g p a b c d; cbn beta.
    by tetrahedron_ind f a b c d.
Defined.

Definition tetrajoinrecdata_id_cycle_nat {A B C D P Q : Type}
  (h : P -> Q) (f : TetraJoinRecData A B C D P)
  : tetrajoinrecdata_fun h (tetrajoinrecdata_id_cycle f)
    $== tetrajoinrecdata_id_cycle (tetrajoinrecdata_fun h f).
Proof.
  bundle_tetrajoinrecpath.
  1-4: reflexivity.
  - intros c b; exact (ap_V h (tj23 f b c)).
  - intros d b; exact (ap_V h (tj24 f b d)).
  - intros a c d; exact (equiv_p1_1q 1).
  - intros a c b; by tetrajoin_face_ind f a b c _X_.
  - intros a d b; by tetrajoin_face_ind f a b _X_ d.
  - intros c d b; by tetrajoin_face_ind f _X_ b c d.
  - intros a c d b; by tetrahedron_ind f a b c d.
Defined.

(** Cycling the base of a cone agrees with cycling the last three vertices of the tetrahedron. The reversed edges use [ap_V] and the corresponding radial faces use [triangle_v_V]. *)
Definition tetrajoinrecdata_join_trijoin_cycle {A A' B C D P : Type}
  (f : A -> A') (g : TriJoinRecData D B C P)
  : TetraJoinRecPath
      (tetrajoinrecdata_join_trijoin f (trijoinrecdata_cycle g))
      (tetrajoinrecdata_id_cycle (tetrajoinrecdata_join_trijoin f g)).
Proof.
  bundle_tetrajoinrecpath.
  1-4: reflexivity.
  - intros b d; exact (ap_V joinr (j12 g d b)).
  - intros c d; exact (ap_V joinr (j13 g d c)).
  - intros a b c; exact (equiv_p1_1q 1).
  - intros a b d; exact (concat_p1 _ @ triangle_v_V (f a) (j12 g d b)).
  - intros a c d; exact (concat_p1 _ @ triangle_v_V (f a) (j13 g d c)).
  - intros b c d; by triangle_ind g d b c.
  - intros a b c d.
    triangle_ind g d b c.
    unfold tetrahedron_triangle_v, triangle_v.
    cbn -[tetrahedron_prism tetrahedron_ind].
    by induction (jglue (f a) g).
Defined.

Definition tetrajoin_rec_id_trijoin_cycle {A B C D P : Type}
  (f : TetraJoinRecData A D B C P)
  : tetrajoin_rec@{_ _ _ _ _ v _} f
      o functor_join idmap (trijoin_cycle@{_ _ _ _ _ _ _ v} B C D)
    == tetrajoin_rec@{_ _ _ _ _ v _} (tetrajoinrecdata_id_cycle f).
Proof.
  (* Work with extracted data so that [P] need not contain the four factors. *)
  apply isinj_tetrajoin_rec_inv.
  change (tetrajoin_rec_inv
    (tetrajoin_rec f o functor_join idmap (trijoin_cycle B C D))
    $== tetrajoin_rec_inv (tetrajoin_rec (tetrajoinrecdata_id_cycle f))).
  transitivity (tetrajoinrecdata_fun (tetrajoin_rec f)
    (tetrajoin_rec_inv (functor_join idmap (trijoin_cycle B C D)))).
  1: exact (tetrajoinrecdata_fun_compose (tetrajoin_rec f)
      (functor_join idmap (trijoin_cycle B C D))
      (tetrajoinrecdata_tetrajoin A B C D)).
  transitivity (tetrajoinrecdata_fun (tetrajoin_rec f)
    (tetrajoinrecdata_id_cycle (tetrajoinrecdata_tetrajoin A D B C))).
  { (* Share the recursors' upper universe [v] instead of introducing two more for the functor instance. *)
    apply (@fmap _ _ _ _ _
      (is0functor_tetrajoinrecdata_fun@{_ _ _ _ _ _ _ _ _ v v v}
        (tetrajoin_rec f))).
    transitivity (tetrajoinrecdata_join_trijoin (idmap : A -> A)
      (trijoin_cycle_recdata B C D)).
    1: exact (tetrajoin_rec_inv_functor_join_trijoin_rec idmap
        (trijoin_cycle_recdata B C D)).
    exact (tetrajoinrecdata_join_trijoin_cycle (idmap : A -> A)
      (trijoinrecdata_trijoin D B C)). }
  transitivity (tetrajoinrecdata_id_cycle (tetrajoin_rec_inv (tetrajoin_rec f))).
  1: exact (tetrajoinrecdata_id_cycle_nat (tetrajoin_rec f)
      (tetrajoinrecdata_tetrajoin A D B C)).
  transitivity (tetrajoinrecdata_id_cycle f).
  1: exact (fmap (@tetrajoinrecdata_id_cycle A D B C P) (tetrajoin_rec_beta f)).
  symmetry; exact (tetrajoin_rec_beta (tetrajoinrecdata_id_cycle f)).
Defined.

(** ** Substitution and balanced interchange *)

(** Both triangle words interchange the first two vertices, leaving the substituted vertex in place. These comparisons include the coherence along the substituted edge. *)
Local Definition trijoinrecdata_subst3_id_sym_cycle {A B C D X P : Type}
  (f : TriJoinRecData A B X P) (r : JoinRecData C D X)
  : TetraJoinRecPath
      (trijoinrecdata_subst3 (trijoinrecdata_id_sym (trijoinrecdata_cycle f)) r)
      (tetrajoinrecdata_swap12 (trijoinrecdata_subst3 f r)).
Proof.
  bundle_tetrajoinrecpath.
  1-3: reflexivity.
  - intros a c; exact (inv_V (j13 f a (jl r c))).
  - intros a d; exact (inv_V (j13 f a (jr r d))).
  - reflexivity.
  - intros b a c; by triangle_ind f a b (jl r c).
  - intros b a d; by triangle_ind f a b (jr r d).
  - intros b c d; exact (equiv_p1_1q 1).
  - intros a c d.
    subst_interval_ind r c d.
    by triangle_ind_two f a _X_ z.
  - intros b a c d.
    subst_interval_ind r c d.
    by triangle_ind f a b z.
Defined.

(** Compare the two words on the triangle before substituting at the third vertex. *)
Local Definition trijoinrecdata_cycle_cycle_id_sym {A B X P : Type}
  (f : TriJoinRecData A B X P)
  : trijoinrecdata_cycle (trijoinrecdata_cycle (trijoinrecdata_id_sym f))
    $== trijoinrecdata_id_sym (trijoinrecdata_cycle f).
Proof.
  bundle_trijoinrecpath; intros; cbn.
  1,3: reflexivity.
  - apply inv_V.
  - by triangle_ind f b a c.
Defined.

Local Definition trijoinrecdata_subst3_cycle_cycle_id_sym
  {A B C D X P : Type}
  (f : TriJoinRecData A B X P) (r : JoinRecData C D X)
  : TetraJoinRecPath
      (trijoinrecdata_subst3 (trijoinrecdata_cycle
        (trijoinrecdata_cycle (trijoinrecdata_id_sym f))) r)
      (tetrajoinrecdata_swap12 (trijoinrecdata_subst3 f r)).
Proof.
  exact (fmap (fun u : TriJoinRecData B A X P => trijoinrecdata_subst3 u r)
      (trijoinrecdata_cycle_cycle_id_sym f)
    $@ trijoinrecdata_subst3_id_sym_cycle f r).
Defined.

(** After contracting the two cocones, only a radial edge and its symmetry beta witness remain. Generalize both edges and the witness before path induction. *)
Local Ltac join_sym_cone_ind X Y x y :=
  unfold triangle_v, tetrahedron_triangle_family;
  cbn -[tetrahedron_prism tetrahedron_ind ap_tetrahedron triangle_ind];
  let F := fresh "F" in set (F := join_sym X Y);
  generalize (join_sym_beta_jglue x y);
  generalize (jglue y x);
  change (joinl y) with (F (joinr y));
  change (joinr x) with (F (joinl x));
  generalize (jglue x y); generalize (joinr (A:=X) y);
  let v := fresh in let e := fresh in intros v e; induction e;
  let q := fresh in let beta := fresh in intros q beta; cbn in beta;
  revert beta;
  let bq := fresh in
  equiv_intro (equiv_ap (equiv_path_inverse _ _) 1 q) bq;
  induction bq;
  reflexivity.

(** Interchanging two binary cocones agrees with symmetry of their join. This is a comparison of complete tetrahedral data, not just the four vertex maps. *)
Definition trijoinrecdata_subst3_join_sym {A B C D X Y : Type}
  (r : JoinRecData A B X) (s : JoinRecData C D Y)
  : TetraJoinRecPath
      (tetrajoinrecdata_fun (join_sym X Y)
        (trijoinrecdata_subst3
          (trijoinrecdata_cycle
            (trijoinrecdata_join_rec (idmap : X -> X) s)) r))
      (tetrajoinrecdata_swap_pairs
        (trijoinrecdata_subst3
          (trijoinrecdata_cycle
            (trijoinrecdata_join_rec (idmap : Y -> Y) r)) s)).
Proof.
  bundle_tetrajoinrecpath.
  - intros c d; exact (ap_compose joinr (join_sym X Y) (jg s c d))^.
  - intros c a.
    exact (ap_V (join_sym X Y) (jglue (jl r a) (jl s c))
      @ ap inverse (join_sym_beta_jglue (jl r a) (jl s c))).
  - intros c b.
    exact (ap_V (join_sym X Y) (jglue (jr r b) (jl s c))
      @ ap inverse (join_sym_beta_jglue (jr r b) (jl s c))).
  - intros d a.
    exact (ap_V (join_sym X Y) (jglue (jl r a) (jr s d))
      @ ap inverse (join_sym_beta_jglue (jl r a) (jr s d))).
  - intros d b.
    exact (ap_V (join_sym X Y) (jglue (jr r b) (jr s d))
      @ ap inverse (join_sym_beta_jglue (jr r b) (jr s d))).
  - intros a b; exact (ap_compose joinl (join_sym X Y) (jg r a b))^.
  - intros c d a.
    subst_interval_ind s c d.
    join_sym_cone_ind X Y (jl r a) z.
  - intros c d b.
    subst_interval_ind s c d.
    join_sym_cone_ind X Y (jr r b) z.
  - intros c a b.
    subst_interval_ind r a b.
    join_sym_cone_ind X Y z (jl s c).
  - intros d a b.
    subst_interval_ind r a b.
    join_sym_cone_ind X Y z (jr s d).
  - intros c d a b.
    subst_interval_ind r a b.
    subst_interval_ind s c d.
    join_sym_cone_ind X Y z z0.
Defined.

(** Rewrite a recursor on the balanced join after the cycle and outer symmetry. This uses binary symmetry and the direct cycle, without any associativity coherence. *)
Definition trijoin_rec_join_sym_cycle {A B C D P : Type}
  (f : TriJoinRecData (Join A B) C D P)
  : trijoin_rec f o join_sym (Join C D) (Join A B)
      o trijoin_cycle A B (Join C D)
    == tetrajoin_rec (tetrajoinrecdata_swap_pairs
      (tetrajoinrecdata_ungroup34 (trijoinrecdata_cycle f))).
Proof.
  apply isinj_tetrajoin_rec_inv.
  change (tetrajoin_rec_inv (trijoin_rec f
      o join_sym (Join C D) (Join A B) o trijoin_cycle A B (Join C D))
    $== tetrajoin_rec_inv (tetrajoin_rec (tetrajoinrecdata_swap_pairs
      (tetrajoinrecdata_ungroup34 (trijoinrecdata_cycle f))))).
  pose (r := joinrecdata_join A B).
  pose (s := joinrecdata_join C D).
  pose (data_cd_ab := trijoinrecdata_subst3
    (trijoinrecdata_cycle
      (trijoinrecdata_join_rec (idmap : Join C D -> _) r)) s).
  pose (data_ab_cd := trijoinrecdata_subst3
    (trijoinrecdata_cycle
      (trijoinrecdata_join_rec (idmap : Join A B -> _) s)) r).
  transitivity (tetrajoinrecdata_fun
    (trijoin_rec f o join_sym (Join C D) (Join A B))
    (tetrajoin_rec_inv (trijoin_cycle A B (Join C D)))).
  1: exact (tetrajoinrecdata_fun_compose
      (trijoin_rec f o join_sym (Join C D) (Join A B))
      (trijoin_cycle A B (Join C D)) (tetrajoinrecdata_tetrajoin A B C D)).
  transitivity (tetrajoinrecdata_fun
    (trijoin_rec f o join_sym (Join C D) (Join A B)) data_cd_ab).
  { apply (fmap (tetrajoinrecdata_fun
      (trijoin_rec f o join_sym (Join C D) (Join A B)))).
    exact (tetrajoin_rec_inv_trijoin_rec
      (trijoin_cycle_recdata A B (Join C D))). }
  transitivity (tetrajoinrecdata_fun (trijoin_rec f)
    (tetrajoinrecdata_fun (join_sym (Join C D) (Join A B)) data_cd_ab)).
  1: exact (tetrajoinrecdata_fun_compose (trijoin_rec f)
      (join_sym (Join C D) (Join A B)) data_cd_ab).
  transitivity (tetrajoinrecdata_fun (trijoin_rec f)
    (tetrajoinrecdata_swap_pairs data_ab_cd)).
  { apply (fmap (tetrajoinrecdata_fun (trijoin_rec f))).
    exact (trijoinrecdata_subst3_join_sym s r). }
  transitivity (tetrajoinrecdata_swap_pairs
    (tetrajoinrecdata_fun (trijoin_rec f) data_ab_cd)).
  1: apply tetrajoinrecdata_swap_pairs_nat.
  transitivity (tetrajoinrecdata_swap_pairs
    (tetrajoinrecdata_ungroup34 (trijoinrecdata_cycle f))).
  2: symmetry; apply tetrajoin_rec_beta.
  apply (fmap (@tetrajoinrecdata_swap_pairs C D A B P)).
  transitivity (trijoinrecdata_subst3 (trijoinrecdata_fun (trijoin_rec f)
    (trijoinrecdata_cycle (trijoinrecdata_trijoin (Join A B) C D))) r).
  1: apply trijoinrecdata_subst3_nat.
  refine (fmap (fun u : TriJoinRecData C D (Join A B) P =>
    trijoinrecdata_subst3 u r) _).
  exact (trijoinrecdata_cycle_nat (trijoin_rec f)
      (trijoinrecdata_trijoin (Join A B) C D)
    $@ fmap (@trijoinrecdata_cycle (Join A B) C D P) (trijoin_rec_beta f)).
Defined.

(** The remaining permutation identity includes the tetrahedral prism. *)
Local Definition tetrajoinrecdata_octagon {A B C D P : Type}
  (f : TetraJoinRecData A B C D P)
  : TetraJoinRecPath
      (tetrajoinrecdata_swap_pairs (tetrajoinrecdata_swap12 f))
      (tetrajoinrecdata_id_cycle
        (tetrajoinrecdata_swap12 (tetrajoinrecdata_id_cycle f))).
Proof.
  bundle_tetrajoinrecpath.
  1-6: reflexivity.
  - intros c d b; by tetrajoin_face_ind f _X_ b c d.
  - intros c d a; by tetrajoin_face_ind f a _X_ c d.
  - intros c b a; by tetrajoin_face_ind f a b c _X_.
  - intros d b a; by tetrajoin_face_ind f a b _X_ d.
  - intros c d b a; by tetrahedron_ind f a b c d.
Defined.

(** ** The octagon *)

(** Read each column downwards. We write [*] for [Join], [cycle] for [trijoin_cycle] and [sym] for [join_sym]. A label [X * f] denotes left whiskering by [X], i.e., [functor_join idmap f] with [X] fixed.
<<
    A * (B * (C * D))          A * (B * (C * D))
            | cycle                    | A * cycle
            v                          v
    (C * D) * (A * B)          A * (D * (B * C))
            | sym                      | A * sym
            v                          v
    (A * B) * (C * D)          A * ((B * C) * D)
            | cycle                    | cycle
            v                          v
    D * ((A * B) * C)          D * (A * (B * C))
            | D * sym                  | D * cycle
            v                          v
    D * (C * (A * B))          D * (C * (A * B))
>>
The left route swaps two pairs of factors, whereas the right route moves [Join B C] as a single factor. *)
Definition octagon_join_cycle (A B C D : Type)
  : functor_join idmap (join_sym (Join A B) C)
      o trijoin_cycle (Join A B) C D
      o join_sym (Join C D) (Join A B)
      o trijoin_cycle A B (Join C D)
    == functor_join idmap (trijoin_cycle A B C)
      o trijoin_cycle A (Join B C) D
      o functor_join idmap (join_sym D (Join B C))
      o functor_join idmap (trijoin_cycle B C D).
Proof.
  tapply (opyon_faithful_0gpd (A:=Type)).
  intros P f.
  (* By the universal property, it suffices to compare the routes after postcomposition with an arbitrary tetrahedral recursor. *)
  pose proof (p := issect_tetrajoin_rec_inv f).
  intro x; refine ((p _)^ @ _ @ p _); clear p.
  generalize (tetrajoin_rec_inv f) as t.
  intro t; clear f.
  (* Keep [Join A B] as the third block, then move it to the first block using the ordinary triple-join recursion rules. *)
  lhs_V napply (tetrajoin_rec_group34 t).
  lhs napply trijoin_rec_id_sym.
  lhs napply trijoin_rec_trijoin_cycle.
  lhs napply trijoin_rec_join_sym_cycle.
  (* On the right, cycle the inner triple, work with [Join B C] as a block, and then ungroup before the final inner cycle. *)
  rhs napply tetrajoin_rec_id_trijoin_cycle.
  rhs_V napply (tetrajoin_rec_group34 (tetrajoinrecdata_id_cycle t)).
  rhs napply trijoin_rec_trijoin_cycle.
  rhs napply trijoin_rec_id_sym.
  rhs napply trijoin_rec_ungroup34.
  rhs napply tetrajoin_rec_id_trijoin_cycle.
  (* Both sides are now tetrajoin recursors. Substitution commutes with the two triangle words, so the grouping round trips leave a pure relabelling identity. *)
  revert x; refine (fmap (@tetrajoin_rec A B C D P) _).
  transitivity (tetrajoinrecdata_swap_pairs (tetrajoinrecdata_swap12
    (tetrajoinrecdata_ungroup34 (tetrajoinrecdata_group34 t)))).
  { apply (fmap (@tetrajoinrecdata_swap_pairs C D A B P)).
    exact (trijoinrecdata_subst3_cycle_cycle_id_sym
      (tetrajoinrecdata_group34 t) (joinrecdata_join A B)). }
  transitivity (tetrajoinrecdata_swap_pairs (tetrajoinrecdata_swap12 t)).
  { apply (fmap (@tetrajoinrecdata_swap_pairs C D A B P)).
    exact (fmap (@tetrajoinrecdata_swap12 D C A B P)
      (tetrajoinrecdata_ungroup34_group34 t)). }
  transitivity (tetrajoinrecdata_id_cycle (tetrajoinrecdata_swap12
    (tetrajoinrecdata_id_cycle t))).
  1: exact (tetrajoinrecdata_octagon t).
  symmetry; apply (fmap (@tetrajoinrecdata_id_cycle A D B C P)).
  transitivity (tetrajoinrecdata_swap12 (tetrajoinrecdata_ungroup34
    (tetrajoinrecdata_group34 (tetrajoinrecdata_id_cycle t)))).
  - exact (trijoinrecdata_subst3_id_sym_cycle
      (tetrajoinrecdata_group34 (tetrajoinrecdata_id_cycle t))
      (joinrecdata_join B C)).
  - exact (fmap (@tetrajoinrecdata_swap12 D A B C P)
      (tetrajoinrecdata_ungroup34_group34 (tetrajoinrecdata_id_cycle t))).
Defined.
