From HoTT Require Import Basics Types.Paths Tactics.
From HoTT.Homotopy.Join Require Import Core TriJoin TetraJoin.
From HoTT.WildCat Require Import Core Universe Equiv EquivGpd
  ZeroGroupoid FunctorCat NatTrans Yoneda.

(** * Grouping two vertices of tetrahedral recursion data *)

(** We replace vertices 3 and 4 by a single vertex indexed by [Join C D]. The faces 134 and 234 give the two radial edges over [jglue c d]. The tetrahedral filler then identifies face 123, transported along [jglue c d], with face 124. *)
Definition equiv_tetrahedron_path_triangle {X P : Type}
  (g : X -> P) {x y : X} (p : x = y) {a b : P} (ab : a = b)
  (h : forall z, a = g z) (k : forall z, b = g z)
  (q : g x = g y) (beta : ap g p = q)
  (abc : ab @ k x = h x) (abd : ab @ k y = h y)
  (acd : h x @ q = h y) (bcd : k x @ q = k y)
  (beta_h : apD h p = transport_paths_Fr p (h x)
    @ ((1 @@ beta) @ acd))
  (beta_k : apD k p = transport_paths_Fr p (k x)
    @ ((1 @@ beta) @ bcd))
  : tetrahedron abc abd acd bcd
    <~> (transport (fun z => ab @ k z = h z) p abc = abd).
Proof.
  induction p.
  cbn in beta; induction beta.
  cbn in beta_h, beta_k |- *.
  revert abc abd acd bcd beta_h beta_k.
  generalize (h x); generalize (k x); generalize (g x).
  clear h k g x.
  intros c bc ac abc.
  revert b c ab ac bc abc; napply triangle_ind.
  intros abd acd bcd beta_h beta_k; cbn in beta_h, beta_k.
  rewrite !concat_1p in beta_h, beta_k.
  induction beta_h, beta_k.
  exact (equiv_concat_r (concat_1p abd) 1).
Defined.

(** The third vertex is a binary join recursor. Its incident edges and triangular face are built by dependent join induction; the latter uses the tetrahedral filler, not just the four triangular faces. *)
Definition tetrajoinrecdata_group34 {A B C D P : Type}
  (f : TetraJoinRecData A B C D P)
  : TriJoinRecData A B (Join C D) P.
Proof.
  pose (g := Join_rec (tj3 f) (tj4 f) (tj34 f)).
  pose (h := fun a => Join_ind (fun z => tj1 f a = g z)
    (tj13 f a) (tj14 f a)
    (fun c d => transport_paths_Fr (jglue c d) (tj13 f a c)
      @ ((1 @@ Join_rec_beta_jglue _ _ _ c d) @ tj134 f a c d))).
  pose (k := fun b => Join_ind (fun z => tj2 f b = g z)
    (tj23 f b) (tj24 f b)
    (fun c d => transport_paths_Fr (jglue c d) (tj23 f b c)
      @ ((1 @@ Join_rec_beta_jglue _ _ _ c d) @ tj234 f b c d))).
  snapply (Build_TriJoinRecData (tj1 f) (tj2 f) g
    (tj12 f) h k).
  intros a b; snapply Join_ind.
  - exact (tj123 f a b).
  - exact (tj124 f a b).
  - intros c d.
    exact (equiv_tetrahedron_path_triangle g (jglue c d) (tj12 f a b)
      (h a) (k b) (tj34 f c d) (Join_rec_beta_jglue _ _ _ c d)
      (tj123 f a b c) (tj124 f a b d)
      (tj134 f a c d) (tj234 f b c d)
      (Join_ind_beta_jglue _ _ _ _ c d)
      (Join_ind_beta_jglue _ _ _ _ c d) (tj1234 f a b c d)).
Defined.

(** Recursion on a fourfold join is triple-join recursion with the last two vertices grouped. All four point computations are judgmental. *)
Definition tetrajoin_rec {A B C D P : Type}
  (f : TetraJoinRecData A B C D P)
  : TetraJoin A B C D $-> P
  := trijoin_rec (tetrajoinrecdata_group34 f).

(** ** Ungrouping and its coherent computation rule *)

(** Moving the third vertex of a family of triangles gives a tetrahedron. The two radial faces are the dependent actions on the incident edges. *)
Definition tetrahedron_triangle_family {X P : Type}
  (g : X -> P) {x y : X} (p : x = y) {a b : P} (ab : a = b)
  (h : forall z, a = g z) (k : forall z, b = g z)
  (abc : forall z, ab @ k z = h z)
  : tetrahedron (abc x) (abc y)
      ((transport_paths_Fr p (h x))^ @ apD h p)
      ((transport_paths_Fr p (k x))^ @ apD k p).
Proof.
  induction p; cbn.
  generalize (abc x); generalize (h x); generalize (k x).
  generalize (g x); clear abc h k g x.
  intros c bc ac abc.
  revert b c ab ac bc abc; napply triangle_ind.
  reflexivity.
Defined.

(** Substitute a binary cocone into the third vertex of triangle data. Keeping the cocone arbitrary permits path induction on its gluing paths. *)
Definition trijoinrecdata_subst3 {A B C D X P : Type}
  (f : TriJoinRecData A B X P) (r : JoinRecData C D X)
  : TetraJoinRecData A B C D P.
Proof.
  snapply (Build_TetraJoinRecData (j1 f) (j2 f)
    (j3 f o jl r) (j3 f o jr r)).
  - exact (j12 f).
  - intros a c; exact (j13 f a (jl r c)).
  - intros a d; exact (j13 f a (jr r d)).
  - intros b c; exact (j23 f b (jl r c)).
  - intros b d; exact (j23 f b (jr r d)).
  - intros c d; exact (ap (j3 f) (jg r c d)).
  - intros a b c; exact (j123 f a b (jl r c)).
  - intros a b d; exact (j123 f a b (jr r d)).
  - intros a c d.
    exact ((transport_paths_Fr (jg r c d) (j13 f a (jl r c)))^
      @ apD (j13 f a) (jg r c d)).
  - intros b c d.
    exact ((transport_paths_Fr (jg r c d) (j23 f b (jl r c)))^
      @ apD (j23 f b) (jg r c d)).
  - intros a b c d.
    exact (tetrahedron_triangle_family (j3 f) (jg r c d) (j12 f a b)
      (j13 f a) (j23 f b) (j123 f a b)).
Defined.

Definition tetrajoinrecdata_ungroup34 {A B C D P : Type}
  (f : TriJoinRecData A B (Join C D) P)
  : TetraJoinRecData A B C D P
  := trijoinrecdata_subst3 f (joinrecdata_join C D).

(** A version of [interval_ind] that does not expand the higher dependent matches before generalization. *)
Ltac subst_interval_ind r c d :=
  let rl := fresh in let rr := fresh in let rg := fresh in
  destruct r as [rl rr rg];
  cbn -[tetrahedron_prism tetrahedron_ind triangle_ind prism_ind square_ind];
  generalize (rg c d); clear rg;
  generalize (rr d); clear rr;
  generalize (rl c); clear rl;
  let z := fresh "z" in intro z; apply paths_ind.

Instance is0functor_trijoinrecdata_subst3 {A B C D X P : Type}
  (r : JoinRecData C D X)
  : Is0Functor (fun f : TriJoinRecData A B X P => trijoinrecdata_subst3 f r).
Proof.
  constructor; intros f g p.
  snapply Build_TetraJoinRecPath.
  - exact (h1 p).
  - exact (h2 p).
  - exact (h3 p o jl r).
  - exact (h3 p o jr r).
  - exact (h12 p).
  - intros a c; exact (h13 p a (jl r c)).
  - intros a d; exact (h13 p a (jr r d)).
  - intros b c; exact (h23 p b (jl r c)).
  - intros b d; exact (h23 p b (jr r d)).
  - intros c d; exact (concat_Ap (h3 p) (jg r c d)).
  - intros a b c; exact (h123 p a b (jl r c)).
  - intros a b d; exact (h123 p a b (jr r d)).
  - intros a c d.
    subst_interval_ind r c d.
    prism_ind_two g p a _X_ z; cbn beta.
    by triangle_ind_two f a _X_ z.
  - intros b c d.
    subst_interval_ind r c d.
    prism_ind_two g p _X_ b z; cbn beta.
    by triangle_ind_two f _X_ b z.
  - intros a b c d.
    subst_interval_ind r c d.
    prism_ind g p a b z; cbn beta.
    by triangle_ind f a b z.
Defined.

Definition trijoinrecdata_subst3_nat {A B C D X P Q : Type}
  (h : P -> Q) (f : TriJoinRecData A B X P) (r : JoinRecData C D X)
  : TetraJoinRecPath (tetrajoinrecdata_fun h (trijoinrecdata_subst3 f r))
      (trijoinrecdata_subst3 (trijoinrecdata_fun h f) r).
Proof.
  bundle_tetrajoinrecpath.
  1-5: reflexivity.
  - intros c d; exact (ap_compose (j3 f) h (jg r c d))^.
  - intros a b c; exact (equiv_p1_1q 1).
  - intros a b d; exact (equiv_p1_1q 1).
  - intros a c d.
    subst_interval_ind r c d.
    by triangle_ind_two f a _X_ z.
  - intros b c d.
    subst_interval_ind r c d.
    by triangle_ind_two f _X_ b z.
  - intros a b c d.
    subst_interval_ind r c d.
    by triangle_ind f a b z.
Defined.

(** The dependent beta rule for the family of triangles recovers the tetrahedral filler coherently with the edge and face beta rules. *)
Local Definition tetrahedron_triangle_family_beta {X P : Type}
  (g : X -> P) {x y : X} (p : x = y) {a b : P} (ab : a = b)
  (h : forall z, a = g z) (k : forall z, b = g z)
  (abc : forall z, ab @ k z = h z)
  (q : g x = g y) (beta : ap g p = q)
  (acd : h x @ q = h y) (bcd : k x @ q = k y)
  (beta_h : apD h p = transport_paths_Fr p (h x)
    @ ((1 @@ beta) @ acd))
  (beta_k : apD k p = transport_paths_Fr p (k x)
    @ ((1 @@ beta) @ bcd))
  (t : tetrahedron (abc x) (abc y) acd bcd)
  (beta_abc : apD abc p = equiv_tetrahedron_path_triangle g p ab h k
    q beta (abc x) (abc y) acd bcd beta_h beta_k t)
  : tetrahedron_prism (tetrahedron_triangle_family g p ab h k abc) t
      (equiv_p1_1q 1) (equiv_p1_1q 1) (equiv_p1_1q 1)
      (equiv_p1_1q 1) (equiv_p1_1q 1) (equiv_p1_1q beta)
      (bundle_prism (abc x) (abc x) 1 1 1 (equiv_p1_1q 1))
      (bundle_prism (abc y) (abc y) 1 1 1 (equiv_p1_1q 1))
      (bundle_prism ((transport_paths_Fr p (h x))^ @ apD h p) acd
        1 1 beta
        (concat_p1 _ @ whiskerL (transport_paths_Fr p (h x))^ beta_h
          @ concat_V_pp _ _))
      (bundle_prism ((transport_paths_Fr p (k x))^ @ apD k p) bcd
        1 1 beta
        (concat_p1 _ @ whiskerL (transport_paths_Fr p (k x))^ beta_k
          @ concat_V_pp _ _)).
Proof.
  induction p; cbn in beta; induction beta.
  (* Keep the prism folded until its boundary comparisons have been eliminated. *)
  cbn -[tetrahedron_prism] in beta_h, beta_k, beta_abc |- *.
  unfold tetrahedron_triangle_family, equiv_tetrahedron_path_triangle
    in beta_abc |- *.
  cbn -[tetrahedron_prism] in beta_abc |- *.
  revert acd bcd beta_h beta_k t beta_abc.
  generalize (abc x); generalize (h x); generalize (k x).
  generalize (g x); clear abc h k g x.
  intros c bc ac abc.
  revert b c ab ac bc abc; napply triangle_ind.
  intros acd bcd beta_h beta_k t beta_abc.
  revert t beta_abc.
  revert beta_h.
  equiv_intro (equiv_ap (equiv_compose'
    (equiv_concat_l 1 1) (equiv_concat_l 1 1)) 1 acd) bh.
  induction bh.
  revert beta_k.
  equiv_intro (equiv_ap (equiv_compose'
    (equiv_concat_l 1 1) (equiv_concat_l 1 1)) 1 bcd) bk.
  induction bk.
  intros t beta_abc; cbn in beta_abc.
  revert beta_abc; equiv_intro (equiv_ap (equiv_concat_r 1 1) 1 t) bt.
  induction bt.
  reflexivity.
Defined.

Definition tetrajoinrecdata_ungroup34_group34 {A B C D P : Type}
  (f : TetraJoinRecData A B C D P)
  : TetraJoinRecPath
      (tetrajoinrecdata_ungroup34 (tetrajoinrecdata_group34 f)) f.
Proof.
  pose (g := tetrajoinrecdata_group34 f).
  bundle_tetrajoinrecpath.
  1-5: reflexivity.
  - intros c d; exact (Join_rec_beta_jglue _ _ _ c d).
  - intros a b c; exact (equiv_p1_1q (idpath (tj123 f a b c))).
  - intros a b d; exact (equiv_p1_1q (idpath (tj124 f a b d))).
  - intros a c d.
    exact (concat_p1 _
      @ whiskerL (transport_paths_Fr (jglue c d) (tj13 f a c))^
          (Join_ind_beta_jglue _ _ _ _ c d)
      @ concat_V_pp _ _).
  - intros b c d.
    exact (concat_p1 _
      @ whiskerL (transport_paths_Fr (jglue c d) (tj23 f b c))^
          (Join_ind_beta_jglue _ _ _ _ c d)
      @ concat_V_pp _ _).
  - intros a b c d.
    exact (tetrahedron_triangle_family_beta (j3 g) (jglue c d)
      (tj12 f a b) (j13 g a) (j23 g b) (j123 g a b)
      (tj34 f c d) (Join_rec_beta_jglue _ _ _ c d)
      (tj134 f a c d) (tj234 f b c d)
      (Join_ind_beta_jglue _ _ _ _ c d)
      (Join_ind_beta_jglue _ _ _ _ c d) (tj1234 f a b c d)
      (Join_ind_beta_jglue _ _ _ _ c d)).
Defined.

(** ** Compatibility with recursion *)

Local Definition ap_triangle_v_reindex_beta {A W X P : Type}
  (F : Join A W -> P) (j : X -> W) (a : A)
  (h : forall z, F (joinl a) = F (joinr (j z)))
  (beta : forall z, ap F (jglue a (j z)) = h z)
  {x y : X} (p : x = y)
  : prism' (ap_triangle F (triangle_v a (ap j p)))
      ((transport_paths_Fr p (h x))^ @ apD h p)
      (beta x) (beta y)
      ((ap_compose joinr F (ap j p))^
        @ (ap_compose j (F o joinr) p)^).
Proof.
  induction p; unfold prism', triangle_v; cbn.
  generalize (beta x); generalize (h x); clear beta h.
  generalize (jglue a (j x)); generalize (joinr (A:=A) (j x)).
  intros z e; induction e.
  intros h beta; cbn in beta; induction beta.
  reflexivity.
Defined.

Local Definition ap_triangle_v_map_beta {B X J P : Type}
  (j : Join B X -> J) (F : J -> P) (b : B)
  (h : forall z, F (j (joinl b)) = F (j (joinr z)))
  (beta : forall z, ap F (ap j (jglue b z)) = h z)
  {x y : X} (p : x = y)
  : prism' (ap_triangle F (ap_triangle j (triangle_v b p)))
      ((transport_paths_Fr p (h x))^ @ apD h p)
      (beta x) (beta y)
      ((ap_compose j F (ap joinr p))^
        @ (ap_compose joinr (F o j) p)^).
Proof.
  induction p; unfold prism', triangle_v; cbn.
  generalize (beta x); generalize (h x); clear beta h.
  generalize (jglue b x); generalize (joinr (A:=B) x).
  intros z e; induction e.
  intros h beta; cbn in beta; induction beta.
  reflexivity.
Defined.

(** The triangle beta witnesses form a family in the third vertex. Their dependent action supplies the top-dimensional comparison when that vertex is split into a join. *)
Local Definition ap_tetrahedron_triangle_family_beta {A B X P : Type}
  (F : TriJoin A B X -> P) (a : A) (b : B)
  (ab : F (join1 a) = F (join2 b))
  (h : forall z, F (join1 a) = F (join3 z))
  (k : forall z, F (join2 b) = F (join3 z))
  (abc : forall z, ab @ k z = h z)
  (beta_ab : ap F (join12 a b) = ab)
  (beta_h : forall z, ap F (join13 a z) = h z)
  (beta_k : forall z, ap F (join23 b z) = k z)
  (beta_abc : forall z, prism' (ap_triangle F (join123 a b z))
    (abc z) beta_ab (beta_h z) (beta_k z))
  {x y : X} (p : x = y)
  : tetrahedron_prism
      (ap_tetrahedron F (tetrahedron_triangle_v a (triangle_v b p)))
      (tetrahedron_triangle_family (F o join3) p ab h k abc)
      (equiv_p1_1q beta_ab) (equiv_p1_1q (beta_h x))
      (equiv_p1_1q (beta_h y)) (equiv_p1_1q (beta_k x))
      (equiv_p1_1q (beta_k y))
      (equiv_p1_1q ((ap_compose joinr F (ap joinr p))^
        @ (ap_compose joinr (F o joinr) p)^))
      (bundle_prism _ _ _ _ _ (beta_abc x))
      (bundle_prism _ _ _ _ _ (beta_abc y))
      (bundle_prism _ _ _ _ _ (ap_triangle_v_reindex_beta F joinr a
        h beta_h p))
      (bundle_prism _ _ _ _ _ (ap_triangle_v_map_beta joinr F b
        k beta_k p)).
Proof.
  induction p.
  unfold ap_triangle_v_reindex_beta, ap_triangle_v_map_beta,
    tetrahedron_triangle_family.
  cbn -[tetrahedron_prism ap_tetrahedron tetrahedron_triangle_v
    triangle_ind].
  generalize (beta_abc x); generalize (beta_h x); generalize (beta_k x).
  generalize (abc x); generalize (h x); generalize (k x).
  clear beta_abc beta_h beta_k abc h k.
  revert ab beta_ab.
  unfold join123, join12, join13, join23, join1, join2, join3.
  generalize (jglue b x); generalize (joinr (A:=B) x).
  intros z e; induction e.
  unfold triangle_v, tetrahedron_triangle_v.
  cbn -[tetrahedron_prism ap_tetrahedron triangle_ind].
  generalize (jglue a (joinl (B:=X) b)).
  generalize (joinr (A:=A) (joinl (B:=X) b)).
  intros z e; induction e.
  intros ab beta_ab k h abc beta_k beta_h beta_abc.
  cbn in beta_ab, beta_k, beta_h.
  induction beta_ab, beta_k, beta_h.
  cbn in beta_abc.
  revert beta_abc; equiv_intro (equiv_ap (equiv_concat_l 1 1) 1 abc) bt.
  induction bt.
  reflexivity.
Defined.

Definition tetrajoin_rec_inv_trijoin_rec {A B C D P : Type}
  (f : TriJoinRecData A B (Join C D) P)
  : TetraJoinRecPath (tetrajoin_rec_inv (trijoin_rec f))
      (tetrajoinrecdata_ungroup34 f).
Proof.
  bundle_tetrajoinrecpath.
  - exact (trijoin_rec_beta_join12 f).
  - intros a c; exact (trijoin_rec_beta_join13 f a (joinl c)).
  - intros a d; exact (trijoin_rec_beta_join13 f a (joinr d)).
  - intros b c; exact (trijoin_rec_beta_join23 f b (joinl c)).
  - intros b d; exact (trijoin_rec_beta_join23 f b (joinr d)).
  - intros c d.
    exact ((ap_compose joinr (trijoin_rec f) (ap joinr (jglue c d)))^
      @ (ap_compose joinr (trijoin_rec f o joinr) (jglue c d))^).
  - intros a b c.
    exact (moveR_pM _ _ _ (trijoin_rec_beta_join123 f a b (joinl c))).
  - intros a b d.
    exact (moveR_pM _ _ _ (trijoin_rec_beta_join123 f a b (joinr d))).
  - intros a c d.
    exact (ap_triangle_v_reindex_beta (trijoin_rec f) joinr a
      (j13 f a) (trijoin_rec_beta_join13 f a) (jglue c d)).
  - intros b c d.
    exact (ap_triangle_v_map_beta joinr (trijoin_rec f) b
      (j23 f b) (trijoin_rec_beta_join23 f b) (jglue c d)).
  - intros a b c d.
    exact (ap_tetrahedron_triangle_family_beta (trijoin_rec f) a b
      (j12 f a b) (j13 f a) (j23 f b) (j123 f a b)
      (trijoin_rec_beta_join12 f a b) (trijoin_rec_beta_join13 f a)
      (trijoin_rec_beta_join23 f b)
      (fun z => moveR_pM _ _ _ (trijoin_rec_beta_join123 f a b z))
      (jglue c d)).
Defined.

(** The triple-join beta rule recovers the ungrouped data, and the binary join beta rule recovers the original tetrahedron.

Project [tetrajoin_rec_beta f] with [th12], [th13], etc. for the edge squares and [th123], [th124], etc. for the face prisms. Since [th1] and [th2] compute to [1], [equiv_p1_1q^-1 (th12 (tetrajoin_rec_beta f) a b)] proves [ap (tetrajoin_rec f) (tetrajoin12 a b) = tj12 f a b]. *)
Definition tetrajoin_rec_beta {A B C D P : Type}
  (f : TetraJoinRecData A B C D P)
  : TetraJoinRecPath (tetrajoin_rec_inv (tetrajoin_rec f)) f.
Proof.
  change (tetrajoin_rec_inv (trijoin_rec (tetrajoinrecdata_group34 f)) $== f).
  transitivity (tetrajoinrecdata_ungroup34 (tetrajoinrecdata_group34 f)).
  - exact (tetrajoin_rec_inv_trijoin_rec (tetrajoinrecdata_group34 f)).
  - exact (tetrajoinrecdata_ungroup34_group34 f).
Defined.

(* Keep unification from unfolding the nested recursors now that we have [tetrajoin_rec_beta]. *)
Local Opaque tetrajoin_rec.

(** ** The natural equivalence of 0-groupoids *)

Definition tetrajoin_rec_inv_natequiv (A B C D : Type)
  : NatEquiv (opyon_0gpd (TetraJoin A B C D))
      (tetrajoinrecdata_0gpd_fun A B C D).
Proof.
  snapply Build_NatEquiv'.
  1: apply tetrajoin_rec_inv_nattrans.
  intro P.
  apply isequiv_0gpd_issurjinj.
  apply Build_IsSurjInj.
  - intro f; cbn in f.
    exists (tetrajoin_rec f).
    exact (tetrajoin_rec_beta f).
  - exact (@isinj_tetrajoin_rec_inv A B C D P).
Defined.

Definition tetrajoin_rec_natequiv (A B C D : Type)
  := natequiv_inverse (tetrajoin_rec_inv_natequiv A B C D).

(** The inverse natural equivalence acts by [tetrajoin_rec] definitionally. *)
Instance is0functor_tetrajoin_rec (A B C D P : Type)
  : Is0Functor (@tetrajoin_rec A B C D P).
Proof.
  change (Is0Functor
    (equiv_fun_0gpd (tetrajoin_rec_natequiv A B C D P))).
  exact _.
Defined.

Definition tetrajoin_rec_nat (A B C D : Type) {P Q : Type}
  (g : P -> Q) (f : TetraJoinRecData A B C D P)
  : tetrajoin_rec (tetrajoinrecdata_fun g f) $== g o tetrajoin_rec f
  := isnat (tetrajoin_rec_natequiv A B C D) g f.

Definition issect_tetrajoin_rec_inv {A B C D P : Type}
  (f : TetraJoin A B C D -> P)
  : tetrajoin_rec (tetrajoin_rec_inv f) $== f
  := cate_issect (tetrajoin_rec_inv_natequiv A B C D P) f.

Definition moveR_tetrajoin_rec {A B C D P : Type}
  {f : TetraJoinRecData A B C D P} {g : TetraJoin A B C D -> P}
  (p : f $== tetrajoin_rec_inv g)
  : tetrajoin_rec f == g
  := moveR_equiv_V_0gpd (tetrajoin_rec_inv_natequiv A B C D P) p.

Definition functor_join_trijoin_rec {A A' B C D P : Type}
  (f : A -> A') (k : TriJoinRecData B C D P)
  : functor_join f (trijoin_rec k)
    == tetrajoin_rec (tetrajoinrecdata_join_trijoin f k).
Proof.
  exact (moveL_equiv_V_0gpd (tetrajoin_rec_inv_natequiv A B C D _)
    (x:=tetrajoinrecdata_join_trijoin f k) (y:=functor_join f (trijoin_rec k))
    (tetrajoin_rec_inv_functor_join_trijoin_rec f k)).
Defined.

(** Splitting the last vertex of a triangle does not change the map it defines on the fourfold join. *)
Definition trijoin_rec_ungroup34 {A B C D P : Type}
  (f : TriJoinRecData A B (Join C D) P)
  : trijoin_rec f == tetrajoin_rec (tetrajoinrecdata_ungroup34 f).
Proof.
  (* Using injectivity directly lets [P] live in a smaller universe than the join. *)
  pose (g := tetrajoinrecdata_ungroup34 f).
  refine (@isinj_tetrajoin_rec_inv A B C D P (trijoin_rec f)
    (tetrajoin_rec g) _).
  change (tetrajoin_rec_inv (trijoin_rec f)
    $== tetrajoin_rec_inv (tetrajoin_rec g)).
  transitivity g.
  - exact (tetrajoin_rec_inv_trijoin_rec f).
  - symmetry; exact (tetrajoin_rec_beta g).
Defined.
