From HoTT Require Import Basics Types.Paths Types.Equiv Tactics.
From HoTT.Homotopy.Join Require Import Core TriJoin.
From HoTT.WildCat Require Import Core Universe Equiv EquivGpd
  ZeroGroupoid FunctorCat NatTrans Yoneda.

(** * The fourfold join *)

(** We describe the fourfold join by four vertices, six edges, four triangular faces, and a tetrahedral coherence. As in [TriJoin.v], this is structure on an iterated binary join, not a new higher inductive type. *)

(** ** Tetrahedra of paths *)

(** The two ways of composing the triangular faces from [(ab @ bc) @ cd] to [ad] agree. *)
Definition tetrahedron {P : Type} {a b c d : P}
  {ab : a = b} {ac : a = c} {ad : a = d}
  {bc : b = c} {bd : b = d} {cd : c = d}
  (abc : ab @ bc = ac) (abd : ab @ bd = ad)
  (acd : ac @ cd = ad) (bcd : bc @ cd = bd)
  := whiskerR abc cd @ acd
    = concat_pp_p ab bc cd @ whiskerL ab bcd @ abd.

(** A filled tetrahedron can be contracted to its first vertex. *)
Definition tetrahedron_ind {P : Type} (a : P)
  (Q : forall (b c d : P)
    (ab : a = b) (ac : a = c) (ad : a = d)
    (bc : b = c) (bd : b = d) (cd : c = d)
    (abc : ab @ bc = ac) (abd : ab @ bd = ad)
    (acd : ac @ cd = ad) (bcd : bc @ cd = bd),
    tetrahedron abc abd acd bcd -> Type)
  (s : Q a a a 1 1 1 1 1 1 1 1 1 1 1)
  : forall b c d ab ac ad bc bd cd abc abd acd bcd abcd,
    Q b c d ab ac ad bc bd cd abc abd acd bcd abcd.
Proof.
  intros b c d ab ac ad bc bd cd abc abd acd bcd.
  induction ab, bc, cd, abc, bcd, abd.
  unfold tetrahedron; cbn.
  equiv_intro (equiv_concat_l (concat_1p acd) 1) abcd.
  revert acd abcd; apply paths_ind_r.
  exact s.
Defined.

(** A prism with constant vertical edges and squares is a path between its triangular faces. *)
Definition equiv_prism_refl {P : Type} {a b c : P}
  {ab : a = b} {ac : a = c} {bc : b = c}
  (abc abc' : ab @ bc = ac)
  : prism abc abc' (equiv_p1_1q 1) (equiv_p1_1q 1) (equiv_p1_1q 1)
    <~> (abc = abc').
Proof.
  revert b c ab ac bc abc abc'; napply triangle_ind.
  intro abc'; unfold prism; cbn.
  refine (equiv_concat_r _ 1).
  exact (concat_1p _ @ whiskerL_1p_1 abc').
Defined.

(** Once the vertical edges are constant, each square identifies two edges. Once the squares are constant, each triangular prism identifies two faces. We use the same reductions to define the final coherence and to prove its induction principle. *)
Local Ltac contract_prism_boundary :=
  do 6 lazymatch goal with
  | |- forall _ : ?p @ 1 = 1 @ ?q, _ =>
    let e := fresh in
    equiv_intro (equiv_p1_1q (p:=p) (q:=q)) e; destruct e
  end;
  do 4 lazymatch goal with
  | |- forall _ : prism ?s ?t _ _ _, _ =>
    let e := fresh in
    equiv_intro (equiv_prism_refl s t)^-1 e; destruct e
  end.

(** A tetrahedral prism has four vertical paths, six squares, and four triangular prisms on its boundary. We define its final coherence by reducing those boundary identifications to reflexivity; it then says that the two tetrahedral fillers agree. *)
Definition tetrahedron_prism {P : Type}
  {a b c d : P}
  {ab : a = b} {ac : a = c} {ad : a = d}
  {bc : b = c} {bd : b = d} {cd : c = d}
  {abc : ab @ bc = ac} {abd : ab @ bd = ad}
  {acd : ac @ cd = ad} {bcd : bc @ cd = bd}
  (t : tetrahedron abc abd acd bcd)
  {a' b' c' d' : P}
  {ab' : a' = b'} {ac' : a' = c'} {ad' : a' = d'}
  {bc' : b' = c'} {bd' : b' = d'} {cd' : c' = d'}
  {abc' : ab' @ bc' = ac'} {abd' : ab' @ bd' = ad'}
  {acd' : ac' @ cd' = ad'} {bcd' : bc' @ cd' = bd'}
  (t' : tetrahedron abc' abd' acd' bcd')
  {k1 : a = a'} {k2 : b = b'} {k3 : c = c'} {k4 : d = d'}
  (k12 : ab @ k2 = k1 @ ab') (k13 : ac @ k3 = k1 @ ac')
  (k14 : ad @ k4 = k1 @ ad') (k23 : bc @ k3 = k2 @ bc')
  (k24 : bd @ k4 = k2 @ bd') (k34 : cd @ k4 = k3 @ cd')
  (k123 : prism abc abc' k12 k13 k23)
  (k124 : prism abd abd' k12 k14 k24)
  (k134 : prism acd acd' k13 k14 k34)
  (k234 : prism bcd bcd' k23 k24 k34)
  : Type.
Proof.
  destruct k1, k2, k3, k4.
  revert k12 k13 k14 k23 k24 k34 k123 k124 k134 k234.
  contract_prism_boundary.
  exact (t = t').
Defined.

Definition tetrahedron_prism_id {P : Type} {a b c d : P}
  {ab : a = b} {ac : a = c} {ad : a = d}
  {bc : b = c} {bd : b = d} {cd : c = d}
  {abc : ab @ bc = ac} {abd : ab @ bd = ad}
  {acd : ac @ cd = ad} {bcd : bc @ cd = bd}
  (t : tetrahedron abc abd acd bcd)
  : tetrahedron_prism t t
      (equiv_p1_1q 1) (equiv_p1_1q 1) (equiv_p1_1q 1)
      (equiv_p1_1q 1) (equiv_p1_1q 1) (equiv_p1_1q 1)
      (prism_id abc) (prism_id abd) (prism_id acd) (prism_id bcd).
Proof.
  revert b c d ab ac ad bc bd cd abc abd acd bcd t.
  napply tetrahedron_ind.
  reflexivity.
Defined.

(** Induction on a tetrahedral prism, with its source fixed. *)
Definition tetrahedron_prism_ind {P : Type}
  (a b c d : P)
  (ab : a = b) (ac : a = c) (ad : a = d)
  (bc : b = c) (bd : b = d) (cd : c = d)
  (abc : ab @ bc = ac) (abd : ab @ bd = ad)
  (acd : ac @ cd = ad) (bcd : bc @ cd = bd)
  (t : tetrahedron abc abd acd bcd)
  (Q : forall (a' b' c' d' : P)
    (ab' : a' = b') (ac' : a' = c') (ad' : a' = d')
    (bc' : b' = c') (bd' : b' = d') (cd' : c' = d')
    (abc' : ab' @ bc' = ac') (abd' : ab' @ bd' = ad')
    (acd' : ac' @ cd' = ad') (bcd' : bc' @ cd' = bd')
    (t' : tetrahedron abc' abd' acd' bcd')
    (k1 : a = a') (k2 : b = b') (k3 : c = c') (k4 : d = d')
    (k12 : ab @ k2 = k1 @ ab') (k13 : ac @ k3 = k1 @ ac')
    (k14 : ad @ k4 = k1 @ ad') (k23 : bc @ k3 = k2 @ bc')
    (k24 : bd @ k4 = k2 @ bd') (k34 : cd @ k4 = k3 @ cd')
    (k123 : prism abc abc' k12 k13 k23)
    (k124 : prism abd abd' k12 k14 k24)
    (k134 : prism acd acd' k13 k14 k34)
    (k234 : prism bcd bcd' k23 k24 k34),
    tetrahedron_prism t t' k12 k13 k14 k23 k24 k34
      k123 k124 k134 k234 -> Type)
  (s : Q a b c d ab ac ad bc bd cd abc abd acd bcd t 1 1 1 1
    (equiv_p1_1q 1) (equiv_p1_1q 1) (equiv_p1_1q 1)
    (equiv_p1_1q 1) (equiv_p1_1q 1) (equiv_p1_1q 1)
    (prism_id abc) (prism_id abd) (prism_id acd) (prism_id bcd)
    (tetrahedron_prism_id t))
  : forall a' b' c' d' ab' ac' ad' bc' bd' cd' abc' abd' acd' bcd' t'
    k1 k2 k3 k4 k12 k13 k14 k23 k24 k34 k123 k124 k134 k234 k1234,
    Q a' b' c' d' ab' ac' ad' bc' bd' cd' abc' abd' acd' bcd' t'
      k1 k2 k3 k4 k12 k13 k14 k23 k24 k34 k123 k124 k134 k234 k1234.
Proof.
  revert b c d ab ac ad bc bd cd abc abd acd bcd t Q s.
  napply tetrahedron_ind.
  intros Q s a' b' c' d' ab' ac' ad' bc' bd' cd'
    abc' abd' acd' bcd' t' k1 k2 k3 k4.
  destruct k1, k2, k3, k4.
  contract_prism_boundary.
  intro k1234.
  cbn in k1234.
  destruct k1234.
  exact s.
Defined.

(** Functions send tetrahedra to tetrahedra. *)
Definition ap_tetrahedron {P Q : Type} (f : P -> Q)
  {a b c d : P}
  {ab : a = b} {ac : a = c} {ad : a = d}
  {bc : b = c} {bd : b = d} {cd : c = d}
  {abc : ab @ bc = ac} {abd : ab @ bd = ad}
  {acd : ac @ cd = ad} {bcd : bc @ cd = bd}
  (t : tetrahedron abc abd acd bcd)
  : tetrahedron (ap_triangle f abc) (ap_triangle f abd)
      (ap_triangle f acd) (ap_triangle f bcd).
Proof.
  revert b c d ab ac ad bc bd cd abc abd acd bcd t.
  napply tetrahedron_ind.
  reflexivity.
Defined.

(** Coning off a triangle using [jglue] gives a tetrahedron. Working with arbitrary paths in [B] lets us prove the coherence by path induction. *)
Definition tetrahedron_triangle_v {A B : Type} (a : A)
  {b c d : B} {bc : b = c} {bd : b = d} {cd : c = d}
  (bcd : bc @ cd = bd)
  : tetrahedron (triangle_v a bc) (triangle_v a bd)
      (triangle_v a cd) (ap_triangle joinr bcd).
Proof.
  induction bc, cd, bcd.
  cbn.
  by induction (jglue a b).
Defined.

(** ** The canonical tetrahedron in a fourfold join *)

Section TetraJoinStructure.
  Context {A B C D : Type}.

  (** Keep the intermediate joins in the output universe. *)
  Definition TetraJoin
    := Join@{_ u u} A (Join@{_ u u} B (Join@{_ _ u} C D)).

  Definition tetrajoin1 : A -> TetraJoin := joinl.
  Definition tetrajoin2 : B -> TetraJoin := fun b => joinr (join1 b).
  Definition tetrajoin3 : C -> TetraJoin := fun c => joinr (join2 c).
  Definition tetrajoin4 : D -> TetraJoin := fun d => joinr (join3 d).

  Definition tetrajoin12 (a : A) (b : B)
    : tetrajoin1 a = tetrajoin2 b
    := jglue a (join1 b).

  Definition tetrajoin13 (a : A) (c : C)
    : tetrajoin1 a = tetrajoin3 c
    := jglue a (join2 c).

  Definition tetrajoin14 (a : A) (d : D)
    : tetrajoin1 a = tetrajoin4 d
    := jglue a (join3 d).

  Definition tetrajoin23 (b : B) (c : C)
    : tetrajoin2 b = tetrajoin3 c
    := ap joinr (join12 b c).

  Definition tetrajoin24 (b : B) (d : D)
    : tetrajoin2 b = tetrajoin4 d
    := ap joinr (join13 b d).

  Definition tetrajoin34 (c : C) (d : D)
    : tetrajoin3 c = tetrajoin4 d
    := ap joinr (join23 c d).

  Definition tetrajoin123 (a : A) (b : B) (c : C)
    : tetrajoin12 a b @ tetrajoin23 b c = tetrajoin13 a c
    := triangle_v a (join12 b c).

  Definition tetrajoin124 (a : A) (b : B) (d : D)
    : tetrajoin12 a b @ tetrajoin24 b d = tetrajoin14 a d
    := triangle_v a (join13 b d).

  Definition tetrajoin134 (a : A) (c : C) (d : D)
    : tetrajoin13 a c @ tetrajoin34 c d = tetrajoin14 a d
    := triangle_v a (join23 c d).

  Definition tetrajoin234 (b : B) (c : C) (d : D)
    : tetrajoin23 b c @ tetrajoin34 c d = tetrajoin24 b d
    := ap_triangle joinr (join123 b c d).

  Definition tetrajoin1234 (a : A) (b : B) (c : C) (d : D)
    : tetrahedron (tetrajoin123 a b c) (tetrajoin124 a b d)
        (tetrajoin134 a c d) (tetrajoin234 b c d)
    := tetrahedron_triangle_v a (join123 b c d).
End TetraJoinStructure.

Arguments TetraJoin A B C D : clear implicits.

(** ** Dependent induction *)

(** The inner three vertices form a triple join. First lift that triple join to [P], then lift the cone from the first vertex. The last hypothesis is a dependent tetrahedral coherence: it compares the two composites of the three lifted cone faces over the inner triangular face. This nested formulation keeps the higher transports manageable. *)
Section TetraJoinInd.
  Context {A B C D : Type} (P : TetraJoin A B C D -> Type)
    (j1' : forall a, P (tetrajoin1 a))
    (j2' : forall b, P (tetrajoin2 b))
    (j3' : forall c, P (tetrajoin3 c))
    (j4' : forall d, P (tetrajoin4 d))
    (j23' : forall b c,
      transport (P o joinr) (join12 b c) (j2' b) = j3' c)
    (j24' : forall b d,
      transport (P o joinr) (join13 b d) (j2' b) = j4' d)
    (j34' : forall c d,
      transport (P o joinr) (join23 c d) (j3' c) = j4' d)
    (j234' : forall b c d, triangleD (P o joinr) (join123 b c d)
      (j23' b c) (j24' b d) (j34' c d)).

  Let inner := trijoin_ind B C D (P o joinr)
    j2' j3' j4' j23' j24' j34' j234'.

  Let cone a x := transport P (jglue a x) (j1' a) = inner x.

  Context
    (j12' : forall a b, cone a (join1 b))
    (j13' : forall a c, cone a (join2 c))
    (j14' : forall a d, cone a (join3 d))
    (j123' : forall a b c,
      transport (cone a) (join12 b c) (j12' a b) = j13' a c)
    (j124' : forall a b d,
      transport (cone a) (join13 b d) (j12' a b) = j14' a d)
    (j134' : forall a c d,
      transport (cone a) (join23 c d) (j13' a c) = j14' a d)
    (j1234' : forall a b c d, triangleD (cone a) (join123 b c d)
      (j123' a b c) (j124' a b d) (j134' a c d)).

  Definition tetrajoin_ind : forall x, P x.
  Proof.
    snapply Join_ind.
    - exact j1'.
    - exact inner.
    - intro a.
      exact (trijoin_ind B C D (cone a)
        (j12' a) (j13' a) (j14' a)
        (j123' a) (j124' a) (j134' a) (j1234' a)).
  Defined.
End TetraJoinInd.

(** ** Data for symmetric recursion *)

(** The tetrahedral field records the compatibility needed to realize all four prescribed triangular faces under recursion. *)
Record TetraJoinRecData {A B C D P : Type} := {
  tj1 : A -> P;
  tj2 : B -> P;
  tj3 : C -> P;
  tj4 : D -> P;
  tj12 : forall a b, tj1 a = tj2 b;
  tj13 : forall a c, tj1 a = tj3 c;
  tj14 : forall a d, tj1 a = tj4 d;
  tj23 : forall b c, tj2 b = tj3 c;
  tj24 : forall b d, tj2 b = tj4 d;
  tj34 : forall c d, tj3 c = tj4 d;
  tj123 : forall a b c, tj12 a b @ tj23 b c = tj13 a c;
  tj124 : forall a b d, tj12 a b @ tj24 b d = tj14 a d;
  tj134 : forall a c d, tj13 a c @ tj34 c d = tj14 a d;
  tj234 : forall b c d, tj23 b c @ tj34 c d = tj24 b d;
  tj1234 : forall a b c d,
    tetrahedron (tj123 a b c) (tj124 a b d)
      (tj134 a c d) (tj234 b c d);
}.

Arguments TetraJoinRecData : clear implicits.
Arguments Build_TetraJoinRecData {A B C D P}%_type_scope
  (tj1 tj2 tj3 tj4 tj12 tj13 tj14 tj23 tj24 tj34
    tj123 tj124 tj134 tj234 tj1234)%_function_scope.

(** Generalize the components of recursion data at selected vertices before applying path induction. A dummy vertex can be used when the goal only involves a face. Keep the induction principles folded during simplification: expanding their dependent matches makes each subsequent generalization traverse much larger terms. *)
Ltac generalize_tetrajoin f a b c d :=
  let f1 := fresh in let f2 := fresh in
  let f3 := fresh in let f4 := fresh in
  let f12 := fresh in let f13 := fresh in let f14 := fresh in
  let f23 := fresh in let f24 := fresh in let f34 := fresh in
  let f123 := fresh in let f124 := fresh in
  let f134 := fresh in let f234 := fresh in let f1234 := fresh in
  destruct f as [f1 f2 f3 f4 f12 f13 f14 f23 f24 f34
    f123 f124 f134 f234 f1234];
  cbn -[tetrahedron_prism tetrahedron_ind tetrahedron_prism_ind
    triangle_ind prism_ind square_ind];
  try generalize (f1234 a b c d); clear f1234;
  try generalize (f234 b c d); clear f234;
  try generalize (f134 a c d); clear f134;
  try generalize (f124 a b d); clear f124;
  try generalize (f123 a b c); clear f123;
  try generalize (f34 c d); clear f34;
  try generalize (f24 b d); clear f24;
  try generalize (f23 b c); clear f23;
  try generalize (f14 a d); clear f14;
  try generalize (f13 a c); clear f13;
  try generalize (f12 a b); clear f12;
  try generalize (f4 d); clear f4;
  try generalize (f3 c); clear f3;
  try generalize (f2 b); clear f2;
  try generalize (f1 a); clear f1.

Ltac tetrahedron_ind f a b c d :=
  generalize_tetrajoin f a b c d;
  intro f;
  apply tetrahedron_ind.

(** Postcomposition acts on every cell of recursion data. *)
Definition tetrajoinrecdata_fun {A B C D P Q : Type}
  (g : P -> Q) (f : TetraJoinRecData A B C D P)
  : TetraJoinRecData A B C D Q.
Proof.
  snapply Build_TetraJoinRecData.
  - exact (g o tj1 f).
  - exact (g o tj2 f).
  - exact (g o tj3 f).
  - exact (g o tj4 f).
  - exact (fun a b => ap g (tj12 f a b)).
  - exact (fun a c => ap g (tj13 f a c)).
  - exact (fun a d => ap g (tj14 f a d)).
  - exact (fun b c => ap g (tj23 f b c)).
  - exact (fun b d => ap g (tj24 f b d)).
  - exact (fun c d => ap g (tj34 f c d)).
  - exact (fun a b c => ap_triangle g (tj123 f a b c)).
  - exact (fun a b d => ap_triangle g (tj124 f a b d)).
  - exact (fun a c d => ap_triangle g (tj134 f a c d)).
  - exact (fun b c d => ap_triangle g (tj234 f b c d)).
  - exact (fun a b c d => ap_tetrahedron g (tj1234 f a b c d)).
Defined.

Definition tetrajoinrecdata_tetrajoin (A B C D : Type)
  : TetraJoinRecData A B C D (TetraJoin A B C D)
  := Build_TetraJoinRecData
      tetrajoin1 tetrajoin2 tetrajoin3 tetrajoin4
      tetrajoin12 tetrajoin13 tetrajoin14
      tetrajoin23 tetrajoin24 tetrajoin34
      tetrajoin123 tetrajoin124 tetrajoin134 tetrajoin234 tetrajoin1234.

Definition tetrajoin_rec_inv {A B C D P : Type}
  (f : TetraJoin A B C D -> P)
  : TetraJoinRecData A B C D P
  := tetrajoinrecdata_fun f (tetrajoinrecdata_tetrajoin A B C D).

(** ** Recursion *)

Definition tetrajoinrecdata_234 {A B C D P : Type}
  (f : TetraJoinRecData A B C D P) : TriJoinRecData B C D P
  := Build_TriJoinRecData (tj2 f) (tj3 f) (tj4 f)
      (tj23 f) (tj24 f) (tj34 f) (tj234 f).

Local Definition tetrajoin_cone_ind_helper
  {X P : Type} (g : X -> P) (x : P)
  {b c d : X} {bc : b = c} {bd : b = d} {cd : c = d}
  (bcd : bc @ cd = bd)
  (hb : x = g b) (hc : x = g c) (hd : x = g d)
  (hbc : hb @ ap g bc = hc) (hbd : hb @ ap g bd = hd)
  (hcd : hc @ ap g cd = hd)
  (t : tetrahedron hbc hbd hcd (ap_triangle g bcd))
  : triangleD (fun y => x = g y) bcd
      (transport_paths_Fr bc hb @ hbc) (transport_paths_Fr bd hb @ hbd)
      (transport_paths_Fr cd hc @ hcd).
Proof.
  unfold triangleD.
  induction bc, cd, bcd.
  cbn in *.
  unfold transport; cbn.
  rewrite ap_idmap.
  generalize dependent (g b).
  intros y hb hc hd hbc hbd hcd t.
  induction hb.
  cbn in hbc, hbd.
  induction hbc, hbd.
  unfold tetrahedron in t; cbn in *.
  rewrite !concat_1p in *.
  exact t.
Defined.

(** Changing the three edges opposite the first vertex transports the whole tetrahedron. *)
Definition tetrahedron_rebase {P : Type} {a b c d : P}
  {ab : a = b} {ac : a = c} {ad : a = d}
  {bc : b = c} {bd : b = d} {cd : c = d}
  {abc : ab @ bc = ac} {abd : ab @ bd = ad}
  {acd : ac @ cd = ad} {bcd : bc @ cd = bd}
  (t : tetrahedron abc abd acd bcd)
  {bc' : b = c} {bd' : b = d} {cd' : c = d}
  (p : bc' = bc) (q : bd' = bd) (r : cd' = cd)
  (bcd' : bc' @ cd' = bd')
  (s : bcd' = (p @@ r) @ bcd @ q^)
  : tetrahedron ((1 @@ p) @ abc) ((1 @@ q) @ abd)
      ((1 @@ r) @ acd) bcd'.
Proof.
  induction p, q, r.
  cbn in s.
  rewrite concat_1p, concat_p1 in s.
  revert bcd' s; apply paths_ind_r.
  change (tetrahedron (1 @ abc) (1 @ abd) (1 @ acd) bcd).
  rewrite (concat_1p abc), (concat_1p abd), (concat_1p acd).
  exact t.
Defined.

Definition tetrajoin_rec_glue {A B C D P : Type}
  (f : TetraJoinRecData A B C D P) (a : A)
  : forall x, tj1 f a = trijoin_rec (tetrajoinrecdata_234 f) x.
Proof.
  set (g := tetrajoinrecdata_234 f).
  snapply trijoin_ind.
  - exact (tj12 f a).
  - exact (tj13 f a).
  - exact (tj14 f a).
  - intros b c; cbn beta.
    exact (transport_paths_Fr _ _
      @ ((1 @@ trijoin_rec_beta_join12 g b c) @ tj123 f a b c)).
  - intros b d; cbn beta.
    exact (transport_paths_Fr _ _
      @ ((1 @@ trijoin_rec_beta_join13 g b d) @ tj124 f a b d)).
  - intros c d; cbn beta.
    exact (transport_paths_Fr _ _
      @ ((1 @@ trijoin_rec_beta_join23 g c d) @ tj134 f a c d)).
  - intros b c d; cbn beta.
    napply tetrajoin_cone_ind_helper.
    napply (tetrahedron_rebase (tj1234 f a b c d)).
    exact (trijoin_rec_beta_join123 g b c d).
Defined.

Definition tetrajoin_rec {A B C D P : Type}
  (f : TetraJoinRecData A B C D P)
  : TetraJoin A B C D $-> P
  := Join_rec (tj1 f) (trijoin_rec (tetrajoinrecdata_234 f))
      (tetrajoin_rec_glue f).

Definition tetrajoin_rec_glue_beta_join12 {A B C D P : Type}
  (f : TetraJoinRecData A B C D P) (a : A) (b : B) (c : C)
  : apD (tetrajoin_rec_glue f a) (join12 b c)
    = transport_paths_Fr _ _
      @ ((1 @@ trijoin_rec_beta_join12 (tetrajoinrecdata_234 f) b c)
        @ tj123 f a b c)
  := Join_ind_beta_jglue _ _ _ _ _ _.

Definition tetrajoin_rec_glue_beta_join13 {A B C D P : Type}
  (f : TetraJoinRecData A B C D P) (a : A) (b : B) (d : D)
  : apD (tetrajoin_rec_glue f a) (join13 b d)
    = transport_paths_Fr _ _
      @ ((1 @@ trijoin_rec_beta_join13 (tetrajoinrecdata_234 f) b d)
        @ tj124 f a b d)
  := Join_ind_beta_jglue _ _ _ _ _ _.

Definition tetrajoin_rec_glue_beta_join23 {A B C D P : Type}
  (f : TetraJoinRecData A B C D P) (a : A) (c : C) (d : D)
  : apD (tetrajoin_rec_glue f a) (join23 c d)
    = transport_paths_Fr _ _
      @ ((1 @@ trijoin_rec_beta_join23 (tetrajoinrecdata_234 f) c d)
        @ tj134 f a c d)
  := trijoin_ind_beta_join23 _ _ _ _ _ _ _ _ c d.

(** The action on a coned triangle can be computed from the action on its edges and the dependent action on the cone. *)
Definition ap_trijoin_general_beta {J W P : Type} (f : J -> P)
  (a : J) (jr : W -> J) (jg : forall w, a = jr w)
  (h : forall w, f a = f (jr w))
  (beta : forall w, ap f (jg w) = h w)
  {b c : W} (p : b = c)
  : ap_trijoin_general f a jr jg p
    = (beta b @@ (ap_compose jr f p)^)
      @ ((transport_paths_Fr p (h b))^ @ apD h p) @ (beta c)^.
Proof.
  induction p; unfold ap_trijoin_general; cbn.
  generalize (beta b); generalize (h b).
  generalize (jg b); generalize (jr b).
  intros y q r s.
  induction q; cbn in s.
  induction s.
  reflexivity.
Defined.

(** A face through the cone point is determined by the computation rules for the radial paths and the inner edge. *)
Local Definition ap_trijoin_beta_face {A W P : Type} (F : Join A W -> P)
  (a : A) (h : forall x, F (joinl a) = F (joinr x))
  (beta : forall x, ap F (jglue a x) = h x)
  {b c : W} (bc : b = c) (q : F (joinr b) = F (joinr c))
  (beta_inner : ap (F o joinr) bc = q)
  (hbc : h b @ q = h c)
  (beta_h : apD h bc = transport_paths_Fr bc (h b)
    @ ((1 @@ beta_inner) @ hbc))
  : ap_triangle F (triangle_v a bc)
    = (beta b @@ ((ap_compose joinr F bc)^ @ beta_inner))
      @ hbc @ (beta c)^.
Proof.
  lhs napply (ap_trijoin_general_beta F (joinl a) joinr (jglue a)
    h beta bc).
  rewrite beta_h.
  rewrite concat_V_pp, concat_p_pp, concat_concat2, concat_p1.
  reflexivity.
Defined.

(** The four point computations are judgmental. *)
Definition tetrajoin_rec_beta_join12 {A B C D P : Type}
  (f : TetraJoinRecData A B C D P) (a : A) (b : B)
  : ap (tetrajoin_rec f) (tetrajoin12 a b) = tj12 f a b
  := Join_rec_beta_jglue _ _ _ _ _.

Definition tetrajoin_rec_beta_join13 {A B C D P : Type}
  (f : TetraJoinRecData A B C D P) (a : A) (c : C)
  : ap (tetrajoin_rec f) (tetrajoin13 a c) = tj13 f a c
  := Join_rec_beta_jglue _ _ _ _ _.

Definition tetrajoin_rec_beta_join14 {A B C D P : Type}
  (f : TetraJoinRecData A B C D P) (a : A) (d : D)
  : ap (tetrajoin_rec f) (tetrajoin14 a d) = tj14 f a d
  := Join_rec_beta_jglue _ _ _ _ _.

Definition tetrajoin_rec_beta_join23 {A B C D P : Type}
  (f : TetraJoinRecData A B C D P) (b : B) (c : C)
  : ap (tetrajoin_rec f) (tetrajoin23 b c) = tj23 f b c.
Proof.
  unfold tetrajoin23.
  lhs_V napply (ap_compose joinr).
  (* Supplying the recursion data explicitly avoids expensive unification through the nested recursor. *)
  exact (trijoin_rec_beta_join12 (tetrajoinrecdata_234 f) b c).
Defined.

Definition tetrajoin_rec_beta_join24 {A B C D P : Type}
  (f : TetraJoinRecData A B C D P) (b : B) (d : D)
  : ap (tetrajoin_rec f) (tetrajoin24 b d) = tj24 f b d.
Proof.
  unfold tetrajoin24.
  lhs_V napply (ap_compose joinr).
  exact (trijoin_rec_beta_join13 (tetrajoinrecdata_234 f) b d).
Defined.

Definition tetrajoin_rec_beta_join34 {A B C D P : Type}
  (f : TetraJoinRecData A B C D P) (c : C) (d : D)
  : ap (tetrajoin_rec f) (tetrajoin34 c d) = tj34 f c d.
Proof.
  unfold tetrajoin34.
  lhs_V napply (ap_compose joinr).
  exact (trijoin_rec_beta_join23 (tetrajoinrecdata_234 f) c d).
Defined.

Definition tetrajoin_rec_beta_join123 {A B C D P : Type}
  (f : TetraJoinRecData A B C D P) (a : A) (b : B) (c : C)
  : ap_triangle (tetrajoin_rec f) (tetrajoin123 a b c)
    = (tetrajoin_rec_beta_join12 f a b @@ tetrajoin_rec_beta_join23 f b c)
      @ tj123 f a b c @ (tetrajoin_rec_beta_join13 f a c)^.
Proof.
  exact (ap_trijoin_beta_face (tetrajoin_rec f) a (tetrajoin_rec_glue f a)
    (Join_rec_beta_jglue (tj1 f)
      (trijoin_rec (tetrajoinrecdata_234 f)) (tetrajoin_rec_glue f) a)
    (join12 b c) _ _ (tj123 f a b c)
    (tetrajoin_rec_glue_beta_join12 f a b c)).
Defined.

Definition tetrajoin_rec_beta_join124 {A B C D P : Type}
  (f : TetraJoinRecData A B C D P) (a : A) (b : B) (d : D)
  : ap_triangle (tetrajoin_rec f) (tetrajoin124 a b d)
    = (tetrajoin_rec_beta_join12 f a b @@ tetrajoin_rec_beta_join24 f b d)
      @ tj124 f a b d @ (tetrajoin_rec_beta_join14 f a d)^.
Proof.
  exact (ap_trijoin_beta_face (tetrajoin_rec f) a (tetrajoin_rec_glue f a)
    (Join_rec_beta_jglue (tj1 f)
      (trijoin_rec (tetrajoinrecdata_234 f)) (tetrajoin_rec_glue f) a)
    (join13 b d) _ _ (tj124 f a b d)
    (tetrajoin_rec_glue_beta_join13 f a b d)).
Defined.

Definition tetrajoin_rec_beta_join134 {A B C D P : Type}
  (f : TetraJoinRecData A B C D P) (a : A) (c : C) (d : D)
  : ap_triangle (tetrajoin_rec f) (tetrajoin134 a c d)
    = (tetrajoin_rec_beta_join13 f a c @@ tetrajoin_rec_beta_join34 f c d)
      @ tj134 f a c d @ (tetrajoin_rec_beta_join14 f a d)^.
Proof.
  exact (ap_trijoin_beta_face (tetrajoin_rec f) a (tetrajoin_rec_glue f a)
    (Join_rec_beta_jglue (tj1 f)
      (trijoin_rec (tetrajoinrecdata_234 f)) (tetrajoin_rec_glue f) a)
    (join23 c d) _ _ (tj134 f a c d)
    (tetrajoin_rec_glue_beta_join23 f a c d)).
Defined.

Definition ap_triangle_compose {X Y Z : Type} (f : X -> Y) (g : Y -> Z)
  {a b c : X} {ab : a = b} {ac : a = c} {bc : b = c}
  (abc : ab @ bc = ac)
  : ap_triangle g (ap_triangle f abc)
    = ((ap_compose f g ab)^ @@ (ap_compose f g bc)^)
      @ ap_triangle (g o f) abc @ ap_compose f g ac.
Proof.
  revert b c ab ac bc abc; napply triangle_ind.
  reflexivity.
Defined.

Local Definition ap_triangle_compose_beta {X Y Z : Type}
  (F : X -> Y) (G : Y -> Z) {b c d : X}
  {bc : b = c} {bd : b = d} {cd : c = d} (bcd : bc @ cd = bd)
  {qbc : G (F b) = G (F c)} {qbd : G (F b) = G (F d)}
  {qcd : G (F c) = G (F d)}
  (p : ap (G o F) bc = qbc) (q : ap (G o F) bd = qbd)
  (r : ap (G o F) cd = qcd) (qbcd : qbc @ qcd = qbd)
  (s : ap_triangle (G o F) bcd = (p @@ r) @ qbcd @ q^)
  : ap_triangle G (ap_triangle F bcd)
    = (((ap_compose F G bc)^ @ p) @@ ((ap_compose F G cd)^ @ r))
      @ qbcd @ ((ap_compose F G bd)^ @ q)^.
Proof.
  lhs napply (ap_triangle_compose F G bcd).
  refine (whiskerR (whiskerL _ s) _ @ _).
  rewrite inv_pp, inv_V.
  lhs napply (whiskerR (concat_p_pp _ _ _) _).
  lhs napply (whiskerR (whiskerR (concat_p_pp _ _ _) _) _).
  lhs napply (whiskerR (whiskerR
    (whiskerR (concat_concat2 _ _ _ _) _) _) _).
  apply concat_pp_p.
Defined.

Definition tetrajoin_rec_beta_join234 {A B C D P : Type}
  (f : TetraJoinRecData A B C D P) (b : B) (c : C) (d : D)
  : ap_triangle (tetrajoin_rec f) (tetrajoin234 b c d)
    = (tetrajoin_rec_beta_join23 f b c @@ tetrajoin_rec_beta_join34 f c d)
      @ tj234 f b c d @ (tetrajoin_rec_beta_join24 f b d)^.
Proof.
  exact (ap_triangle_compose_beta joinr (tetrajoin_rec f)
    (join123 b c d) _ _ _ (tj234 f b c d)
    (trijoin_rec_beta_join123 (tetrajoinrecdata_234 f) b c d)).
Defined.

(** The final beta rule follows from the dependent triangle beta rule for the cone. All path inductions in this helper are on arbitrary paths, not on join constructors. *)
Local Definition tetrahedron_rec_beta_helper {A W P : Type}
  (F : Join A W -> P) (a : A)
  (h : forall x, F (joinl a) = F (joinr x))
  (beta : forall x, ap F (jglue a x) = h x)
  {b c d : W} {bc : b = c} {bd : b = d} {cd : c = d}
  (bcd : bc @ cd = bd)
  {qbc : F (joinr b) = F (joinr c)}
  {qbd : F (joinr b) = F (joinr d)}
  {qcd : F (joinr c) = F (joinr d)}
  (p : ap (F o joinr) bc = qbc) (q : ap (F o joinr) bd = qbd)
  (r : ap (F o joinr) cd = qcd)
  (qbcd : qbc @ qcd = qbd)
  (s : ap_triangle (F o joinr) bcd = (p @@ r) @ qbcd @ q^)
  (hbc : h b @ qbc = h c) (hbd : h b @ qbd = h d)
  (hcd : h c @ qcd = h d)
  (t : tetrahedron hbc hbd hcd qbcd)
  (beta_hbc : apD h bc = transport_paths_Fr bc (h b)
    @ ((1 @@ p) @ hbc))
  (beta_hbd : apD h bd = transport_paths_Fr bd (h b)
    @ ((1 @@ q) @ hbd))
  (beta_hcd : apD h cd = transport_paths_Fr cd (h c)
    @ ((1 @@ r) @ hcd))
  (beta_t : triangleD_change (fun x => F (joinl a) = F (joinr x)) bcd
      beta_hbc beta_hbd beta_hcd (apD_triangle h bcd)
    = tetrajoin_cone_ind_helper (F o joinr) (F (joinl a)) bcd
        (h b) (h c) (h d) ((1 @@ p) @ hbc) ((1 @@ q) @ hbd)
        ((1 @@ r) @ hcd)
        (tetrahedron_rebase t p q r (ap_triangle (F o joinr) bcd) s))
  : tetrahedron_prism
      (ap_tetrahedron F (tetrahedron_triangle_v a bcd)) t
      (equiv_p1_1q (beta b)) (equiv_p1_1q (beta c))
      (equiv_p1_1q (beta d))
      (equiv_p1_1q ((ap_compose joinr F bc)^ @ p))
      (equiv_p1_1q ((ap_compose joinr F bd)^ @ q))
      (equiv_p1_1q ((ap_compose joinr F cd)^ @ r))
      (bundle_prism _ _ _ _ _ (moveR_pM _ _ _
        (ap_trijoin_beta_face F a h beta bc qbc p hbc beta_hbc)))
      (bundle_prism _ _ _ _ _ (moveR_pM _ _ _
        (ap_trijoin_beta_face F a h beta bd qbd q hbd beta_hbd)))
      (bundle_prism _ _ _ _ _ (moveR_pM _ _ _
        (ap_trijoin_beta_face F a h beta cd qcd r hcd beta_hcd)))
      (bundle_prism _ _ _ _ _ (moveR_pM _ _ _
        (ap_triangle_compose_beta joinr F bcd p q r qbcd s))).
Proof.
  revert c d bc bd cd bcd qbc qbd qcd p q r qbcd s hbc hbd hcd t
    beta_hbc beta_hbd beta_hcd beta_t.
  napply triangle_ind.
  intros qbc qbd qcd p q r qbcd s hbc hbd hcd t
    beta_hbc beta_hbd beta_hcd beta_t.
  cbn in p, q, r.
  induction p, q, r.
  revert hbc hbd hcd t beta_hbc beta_hbd beta_hcd beta_t.
  revert s; equiv_intro (equiv_ap (equiv_concat_lr 1 1) 1 qbcd) sbcd.
  destruct sbcd.
  intros hbc hbd hcd t beta_hbc beta_hbd beta_hcd beta_t.
  unfold ap_trijoin_beta_face, ap_triangle_compose_beta,
    ap_trijoin_general_beta, ap_trijoin_general, ap_triangle_compose,
    triangleD_change, apD_triangle, tetrahedron_rebase,
    tetrajoin_cone_ind_helper in *.
  cbn -[tetrahedron_prism] in *.
  unfold triangleD, transport in beta_t; cbn in beta_t.
  revert hbc hbd hcd t beta_hbc beta_hbd beta_hcd beta_t.
  generalize (beta b); generalize (h b).
  clear beta h.
  generalize (jglue a b); generalize (joinr (A:=A) b).
  intros y e; induction e.
  intros hb betab; cbn in betab; induction betab.
  intros hbc hbd hcd t beta_hbc beta_hbd beta_hcd beta_t.
  cbn -[tetrahedron_prism] in *.
  (* Each remaining face occurs under two left unit paths in its beta rule. *)
  revert t beta_t.
  revert beta_hbc; equiv_intro (equiv_ap (equiv_compose'
    (equiv_concat_l 1 1) (equiv_concat_l 1 1)) 1 hbc) ebc.
  destruct ebc.
  revert beta_hbd; equiv_intro (equiv_ap (equiv_compose'
    (equiv_concat_l 1 1) (equiv_concat_l 1 1)) 1 hbd) ebd.
  destruct ebd.
  revert beta_hcd; equiv_intro (equiv_ap (equiv_compose'
    (equiv_concat_l 1 1) (equiv_concat_l 1 1)) 1 hcd) ecd.
  destruct ecd.
  intros t beta_t; exact beta_t.
Defined.

Definition tetrajoin_rec_beta_join1234 {A B C D P : Type}
  (f : TetraJoinRecData A B C D P) (a : A) (b : B) (c : C) (d : D)
  : tetrahedron_prism
      (ap_tetrahedron (tetrajoin_rec f) (tetrajoin1234 a b c d))
      (tj1234 f a b c d)
      (equiv_p1_1q (tetrajoin_rec_beta_join12 f a b))
      (equiv_p1_1q (tetrajoin_rec_beta_join13 f a c))
      (equiv_p1_1q (tetrajoin_rec_beta_join14 f a d))
      (equiv_p1_1q (tetrajoin_rec_beta_join23 f b c))
      (equiv_p1_1q (tetrajoin_rec_beta_join24 f b d))
      (equiv_p1_1q (tetrajoin_rec_beta_join34 f c d))
      (bundle_prism _ _ _ _ _
        (moveR_pM _ _ _ (tetrajoin_rec_beta_join123 f a b c)))
      (bundle_prism _ _ _ _ _
        (moveR_pM _ _ _ (tetrajoin_rec_beta_join124 f a b d)))
      (bundle_prism _ _ _ _ _
        (moveR_pM _ _ _ (tetrajoin_rec_beta_join134 f a c d)))
      (bundle_prism _ _ _ _ _
        (moveR_pM _ _ _ (tetrajoin_rec_beta_join234 f b c d))).
Proof.
  napply (tetrahedron_rec_beta_helper (tetrajoin_rec f) a
    (tetrajoin_rec_glue f a)
    (Join_rec_beta_jglue (tj1 f)
      (trijoin_rec (tetrajoinrecdata_234 f)) (tetrajoin_rec_glue f) a)
    (join123 b c d) _ _ _ (tj234 f b c d)
    (trijoin_rec_beta_join123 (tetrajoinrecdata_234 f) b c d)
    (tj123 f a b c) (tj124 f a b d) (tj134 f a c d)
    (tj1234 f a b c d)
    (tetrajoin_rec_glue_beta_join12 f a b c)
    (tetrajoin_rec_glue_beta_join13 f a b d)
    (tetrajoin_rec_glue_beta_join23 f a c d)).
  exact (trijoin_ind_beta_join123 _ _ _ _ _ _ _ _ b c d).
Defined.

(** ** Homotopies of recursion data *)

Record TetraJoinRecPath {A B C D P : Type}
  {f g : TetraJoinRecData A B C D P} := {
  th1 : forall a, tj1 f a = tj1 g a;
  th2 : forall b, tj2 f b = tj2 g b;
  th3 : forall c, tj3 f c = tj3 g c;
  th4 : forall d, tj4 f d = tj4 g d;
  th12 : forall a b, tj12 f a b @ th2 b = th1 a @ tj12 g a b;
  th13 : forall a c, tj13 f a c @ th3 c = th1 a @ tj13 g a c;
  th14 : forall a d, tj14 f a d @ th4 d = th1 a @ tj14 g a d;
  th23 : forall b c, tj23 f b c @ th3 c = th2 b @ tj23 g b c;
  th24 : forall b d, tj24 f b d @ th4 d = th2 b @ tj24 g b d;
  th34 : forall c d, tj34 f c d @ th4 d = th3 c @ tj34 g c d;
  th123 : forall a b c,
    prism (tj123 f a b c) (tj123 g a b c)
      (th12 a b) (th13 a c) (th23 b c);
  th124 : forall a b d,
    prism (tj124 f a b d) (tj124 g a b d)
      (th12 a b) (th14 a d) (th24 b d);
  th134 : forall a c d,
    prism (tj134 f a c d) (tj134 g a c d)
      (th13 a c) (th14 a d) (th34 c d);
  th234 : forall b c d,
    prism (tj234 f b c d) (tj234 g b c d)
      (th23 b c) (th24 b d) (th34 c d);
  th1234 : forall a b c d,
    tetrahedron_prism (tj1234 f a b c d) (tj1234 g a b c d)
      (th12 a b) (th13 a c) (th14 a d)
      (th23 b c) (th24 b d) (th34 c d)
      (th123 a b c) (th124 a b d) (th134 a c d) (th234 b c d);
}.

Arguments TetraJoinRecPath {A B C D P} f g.

(** The primed records keep the four vertex maps fixed, so that a comparison only asks for the six edge, four face, and one tetrahedral compatibilities. *)
Record TetraJoinRecData' {A B C D P : Type}
  {tj1' : A -> P} {tj2' : B -> P} {tj3' : C -> P} {tj4' : D -> P} := {
  tj12' : forall a b, tj1' a = tj2' b;
  tj13' : forall a c, tj1' a = tj3' c;
  tj14' : forall a d, tj1' a = tj4' d;
  tj23' : forall b c, tj2' b = tj3' c;
  tj24' : forall b d, tj2' b = tj4' d;
  tj34' : forall c d, tj3' c = tj4' d;
  tj123' : forall a b c, tj12' a b @ tj23' b c = tj13' a c;
  tj124' : forall a b d, tj12' a b @ tj24' b d = tj14' a d;
  tj134' : forall a c d, tj13' a c @ tj34' c d = tj14' a d;
  tj234' : forall b c d, tj23' b c @ tj34' c d = tj24' b d;
  tj1234' : forall a b c d,
    tetrahedron (tj123' a b c) (tj124' a b d)
      (tj134' a c d) (tj234' b c d);
}.

Arguments TetraJoinRecData' {A B C D P} tj1' tj2' tj3' tj4'.
Arguments Build_TetraJoinRecData' {A B C D P}%_type_scope
  (tj1' tj2' tj3' tj4' tj12' tj13' tj14' tj23' tj24' tj34'
    tj123' tj124' tj134' tj234' tj1234')%_function_scope.

Record TetraJoinRecPath' {A B C D P : Type}
  {tj1' : A -> P} {tj2' : B -> P} {tj3' : C -> P} {tj4' : D -> P}
  {f g : TetraJoinRecData' tj1' tj2' tj3' tj4'} := {
  th12' : forall a b, tj12' f a b = tj12' g a b;
  th13' : forall a c, tj13' f a c = tj13' g a c;
  th14' : forall a d, tj14' f a d = tj14' g a d;
  th23' : forall b c, tj23' f b c = tj23' g b c;
  th24' : forall b d, tj24' f b d = tj24' g b d;
  th34' : forall c d, tj34' f c d = tj34' g c d;
  th123' : forall a b c, prism' (tj123' f a b c) (tj123' g a b c)
    (th12' a b) (th13' a c) (th23' b c);
  th124' : forall a b d, prism' (tj124' f a b d) (tj124' g a b d)
    (th12' a b) (th14' a d) (th24' b d);
  th134' : forall a c d, prism' (tj134' f a c d) (tj134' g a c d)
    (th13' a c) (th14' a d) (th34' c d);
  th234' : forall b c d, prism' (tj234' f b c d) (tj234' g b c d)
    (th23' b c) (th24' b d) (th34' c d);
  th1234' : forall a b c d,
    tetrahedron_prism (tj1234' f a b c d) (tj1234' g a b c d)
      (equiv_p1_1q (th12' a b)) (equiv_p1_1q (th13' a c))
      (equiv_p1_1q (th14' a d)) (equiv_p1_1q (th23' b c))
      (equiv_p1_1q (th24' b d)) (equiv_p1_1q (th34' c d))
      (bundle_prism _ _ _ _ _ (th123' a b c))
      (bundle_prism _ _ _ _ _ (th124' a b d))
      (bundle_prism _ _ _ _ _ (th134' a c d))
      (bundle_prism _ _ _ _ _ (th234' b c d));
}.

Arguments TetraJoinRecPath' {A B C D P tj1' tj2' tj3' tj4'} f g.

Definition bundle_tetrajoinrecdata {A B C D P : Type}
  {tj1' : A -> P} {tj2' : B -> P} {tj3' : C -> P} {tj4' : D -> P}
  (f : TetraJoinRecData' tj1' tj2' tj3' tj4')
  : TetraJoinRecData A B C D P
  := Build_TetraJoinRecData tj1' tj2' tj3' tj4'
      (tj12' f) (tj13' f) (tj14' f) (tj23' f) (tj24' f) (tj34' f)
      (tj123' f) (tj124' f) (tj134' f) (tj234' f) (tj1234' f).

Definition unbundle_tetrajoinrecdata {A B C D P : Type}
  (f : TetraJoinRecData A B C D P)
  : TetraJoinRecData' (tj1 f) (tj2 f) (tj3 f) (tj4 f)
  := Build_TetraJoinRecData' (tj1 f) (tj2 f) (tj3 f) (tj4 f)
      (tj12 f) (tj13 f) (tj14 f) (tj23 f) (tj24 f) (tj34 f)
      (tj123 f) (tj124 f) (tj134 f) (tj234 f) (tj1234 f).

Definition bundle_tetrajoinrecpath {A B C D P : Type}
  {tj1' : A -> P} {tj2' : B -> P} {tj3' : C -> P} {tj4' : D -> P}
  {f g : TetraJoinRecData' tj1' tj2' tj3' tj4'} (h : TetraJoinRecPath' f g)
  : TetraJoinRecPath (bundle_tetrajoinrecdata f) (bundle_tetrajoinrecdata g).
Proof.
  snapply Build_TetraJoinRecPath.
  1-4: reflexivity.
  1-6: intros; apply equiv_p1_1q.
  - apply (th12' h).
  - apply (th13' h).
  - apply (th14' h).
  - apply (th23' h).
  - apply (th24' h).
  - apply (th34' h).
  - intros a b c; cbn beta zeta; apply bundle_prism, (th123' h).
  - intros a b d; cbn beta zeta; apply bundle_prism, (th124' h).
  - intros a c d; cbn beta zeta; apply bundle_prism, (th134' h).
  - intros b c d; cbn beta zeta; apply bundle_prism, (th234' h).
  - intros a b c d; exact (th1234' h a b c d).
Defined.

Ltac bundle_tetrajoinrecpath :=
  hnf;
  match goal with |- TetraJoinRecPath ?F ?G =>
    refine (bundle_tetrajoinrecpath (f:=unbundle_tetrajoinrecdata F)
      (g:=unbundle_tetrajoinrecdata G) _) end;
  snapply Build_TetraJoinRecPath'.

Definition tetrajoin_rec_beta' {A B C D P : Type}
  (f : TetraJoinRecData A B C D P)
  : TetraJoinRecPath'
      (unbundle_tetrajoinrecdata (tetrajoin_rec_inv (tetrajoin_rec f)))
      (unbundle_tetrajoinrecdata f).
Proof.
  snapply Build_TetraJoinRecPath'; cbn beta.
  - exact (tetrajoin_rec_beta_join12 f).
  - exact (tetrajoin_rec_beta_join13 f).
  - exact (tetrajoin_rec_beta_join14 f).
  - exact (tetrajoin_rec_beta_join23 f).
  - exact (tetrajoin_rec_beta_join24 f).
  - exact (tetrajoin_rec_beta_join34 f).
  - intros a b c.
    exact (moveR_pM _ _ _ (tetrajoin_rec_beta_join123 f a b c)).
  - intros a b d.
    exact (moveR_pM _ _ _ (tetrajoin_rec_beta_join124 f a b d)).
  - intros a c d.
    exact (moveR_pM _ _ _ (tetrajoin_rec_beta_join134 f a c d)).
  - intros b c d.
    exact (moveR_pM _ _ _ (tetrajoin_rec_beta_join234 f b c d)).
  - intros a b c d; exact (tetrajoin_rec_beta_join1234 f a b c d).
Defined.

Definition tetrajoin_rec_beta {A B C D P : Type}
  (f : TetraJoinRecData A B C D P)
  : TetraJoinRecPath (tetrajoin_rec_inv (tetrajoin_rec f)) f
  := bundle_tetrajoinrecpath (tetrajoin_rec_beta' f).

(** ** Injectivity of the map extracting recursion data *)

Local Instance isequiv_moveR_Vp_p_inv {A : Type} {w x y z : A}
  (p : x = w) (q : x = y) (r : y = z) (s : w = z)
  : IsEquiv (moveR_Vp_p_inv p q r s).
Proof.
  unfold moveR_Vp_p_inv.
  change (IsEquiv (concat_l (concat_pp_p p^ q r)
    o moveR_Vp (q @ r) s p o @inverse _ (p @ s) (q @ r))).
  exact _.
Defined.

(** At a constant triangle, converting a prism to a dependent triangle is an equivalence on its fillers. *)
Local Instance isequiv_prism_triangleD_refl (P : Type) (x : P)
  : IsEquiv (@prism_triangleD P P idmap idmap x x x 1 1 1 1
    1 1 1 1 1 1).
Proof.
  unfold prism_triangleD; cbn.
  change (IsEquiv
    (ap (concat_l (idpath (idpath x)) o concat_l (idpath (idpath x))
      o moveR_Vp_p_inv (idpath x) (idpath x) (idpath x) (idpath x))
      o @inverse (idpath x = idpath x) 1 1)).
  assert (E : IsEquiv (concat_l (idpath (idpath x))
    o concat_l (idpath (idpath x))
    o moveR_Vp_p_inv (idpath x) (idpath x) (idpath x) (idpath x))) by exact _.
  nrefine (@isequiv_compose _ _ _
    (@inverse (idpath x = idpath x) 1 1) _
    (@ap _ _ (concat_l (idpath (idpath x))
      o concat_l (idpath (idpath x))
      o moveR_Vp_p_inv (idpath x) (idpath x) (idpath x) (idpath x)) 1 1) _).
  - exact _.
  - exact (@isequiv_ap _ _ _ E 1 1).
Defined.

(** If all other faces are constant, the tetrahedral prism determines its remaining face. *)
Local Definition tetrahedron_prism_134 {P : Type} {x : P}
  (acd : (1 : x = x) @ 1 = 1)
  (h : prism 1 acd 1 1 1)
  (t : @tetrahedron P x x x x 1 1 1 1 1 1 1 1 acd 1)
  (k : tetrahedron_prism
    (1 : @tetrahedron P x x x x 1 1 1 1 1 1 1 1 1 1)
    t 1 1 1 1 1 1 1 1 h 1)
  : equiv_prism_refl 1 acd h = t^ @ concat_1p acd.
Proof.
  revert t k.
  revert h; equiv_intro (equiv_prism_refl 1 acd)^-1 e.
  destruct e.
  intros t k.
  cbn in k.
  destruct k.
  reflexivity.
Defined.

(** Lift a triangular prism to an edge of the cone homotopy. *)
Local Definition tetrajoin_recpath_cone {A W P : Type}
  (F G : Join A W -> P) (a : A)
  (Ha : F (joinl a) = G (joinl a))
  (H : forall x, F (joinr x) = G (joinr x))
  {b c : W} (bc : b = c)
  (Hb : ap F (jglue a b) @ H b = Ha @ ap G (jglue a b))
  (Hc : ap F (jglue a c) @ H c = Ha @ ap G (jglue a c))
  (Hbc : ap F (ap joinr bc) @ H c = H b @ ap G (ap joinr bc))
  (Habc : prism (ap_triangle F (triangle_v a bc))
    (ap_triangle G (triangle_v a bc)) Hb Hc Hbc)
  (beta : apD H bc
    = transport_compose (fun x => F x = G x) joinr bc (H b)
      @ transport_paths_FlFr' (ap joinr bc) (H b) (H c) Hbc)
  : transport
      (fun x => transport (fun y => F y = G y) (jglue a x) Ha = H x) bc
      (transport_paths_FlFr' (jglue a b) Ha (H b) Hb)
    = transport_paths_FlFr' (jglue a c) Ha (H c) Hc
  := transport_paths_FlFr_D bc _ @ ((1 @@ beta)
    @ TriJoin.trijoin_ind_helper (fun x => F x = G x) a b c bc
      Ha (H b) (H c) _ _ _ (prism_triangleD Habc)).

(** The tetrahedral prism supplies the dependent triangle needed to extend the cone homotopy over the inner triple join. *)
Local Definition isinj_tetrajoin_rec_inv_helper {A W P : Type}
  (F G : Join A W -> P) (a : A) (Ha : F (joinl a) = G (joinl a))
  (H : forall x, F (joinr x) = G (joinr x))
  {b c d : W} {bc : b = c} {bd : b = d} {cd : c = d}
  (bcd : bc @ cd = bd)
  (Hb : ap F (jglue a b) @ H b = Ha @ ap G (jglue a b))
  (Hc : ap F (jglue a c) @ H c = Ha @ ap G (jglue a c))
  (Hd : ap F (jglue a d) @ H d = Ha @ ap G (jglue a d))
  (Hbc : ap F (ap joinr bc) @ H c = H b @ ap G (ap joinr bc))
  (Hbd : ap F (ap joinr bd) @ H d = H b @ ap G (ap joinr bd))
  (Hcd : ap F (ap joinr cd) @ H d = H c @ ap G (ap joinr cd))
  (Habc : prism (ap_triangle F (triangle_v a bc))
    (ap_triangle G (triangle_v a bc)) Hb Hc Hbc)
  (Habd : prism (ap_triangle F (triangle_v a bd))
    (ap_triangle G (triangle_v a bd)) Hb Hd Hbd)
  (Hacd : prism (ap_triangle F (triangle_v a cd))
    (ap_triangle G (triangle_v a cd)) Hc Hd Hcd)
  (Hbcd : prism (ap_triangle F (ap_triangle joinr bcd))
    (ap_triangle G (ap_triangle joinr bcd)) Hbc Hbd Hcd)
  (Ht : tetrahedron_prism
    (ap_tetrahedron F (tetrahedron_triangle_v a bcd))
    (ap_tetrahedron G (tetrahedron_triangle_v a bcd))
    Hb Hc Hd Hbc Hbd Hcd Habc Habd Hacd Hbcd)
  (beta_bc : apD H bc
    = transport_compose (fun x => F x = G x) joinr bc (H b)
      @ transport_paths_FlFr' (ap joinr bc) (H b) (H c) Hbc)
  (beta_bd : apD H bd
    = transport_compose (fun x => F x = G x) joinr bd (H b)
      @ transport_paths_FlFr' (ap joinr bd) (H b) (H d) Hbd)
  (beta_cd : apD H cd
    = transport_compose (fun x => F x = G x) joinr cd (H c)
      @ transport_paths_FlFr' (ap joinr cd) (H c) (H d) Hcd)
  (beta_t : triangleD_change (fun x => F (joinr x) = G (joinr x)) bcd
      beta_bc beta_bd beta_cd (apD_triangle H bcd)
    = triangleD_reindex joinr (fun x => F x = G x) bcd
        (prism_triangleD Hbcd))
  : triangleD
      (fun x => transport (fun y => F y = G y) (jglue a x) Ha = H x) bcd
      (tetrajoin_recpath_cone F G a Ha H bc Hb Hc Hbc Habc beta_bc)
      (tetrajoin_recpath_cone F G a Ha H bd Hb Hd Hbd Habd beta_bd)
      (tetrajoin_recpath_cone F G a Ha H cd Hc Hd Hcd Hacd beta_cd).
Proof.
  revert c d bc bd cd bcd Hb Hc Hd Hbc Hbd Hcd Habc Habd Hacd Hbcd Ht
    beta_bc beta_bd beta_cd beta_t.
  napply triangle_ind.
  intros Hb Hc Hd Hbc Hbd Hcd Habc Habd Hacd Hbcd Ht
    beta_bc beta_bd beta_cd beta_t.
  unfold triangleD_change, apD_triangle, triangleD_reindex,
    tetrajoin_recpath_cone, TriJoin.trijoin_ind_helper, prism_triangleD,
    transport_paths_FlFr' in *.
  cbn -[tetrahedron_prism] in *.
  unfold triangleD, transport in *; cbn -[tetrahedron_prism] in *.
  revert Hb Hc Hd Hbc Hbd Hcd Habc Habd Hacd Hbcd Ht
    beta_bc beta_bd beta_cd beta_t.
  generalize (H b); clear H.
  generalize (jglue a b); generalize (joinr (A:=A) b).
  intros y e; induction e; cbn -[tetrahedron_prism].
  generalize dependent (F (joinl a)); intro fx; clear F.
  generalize dependent (G (joinl a)); intro gx; clear G a.
  intros Ha h Hb Hc Hd Hbc Hbd Hcd Habc Habd Hacd Hbcd Ht
    beta_bc beta_bd beta_cd beta_t.
  revert Hc Hd Habc Habd Hacd Ht.
  revert Hb; equiv_intro (equiv_1p_q1 (p:=h) (q:=Ha)) eb.
  destruct eb.
  induction h.
  intros Hc Hd Habc Habd Hacd Ht.
  cbn -[tetrahedron_prism] in *.
  pose (E := equiv_concat_l (idpath (idpath fx)) (idpath fx)
    oE equiv_concat_l (idpath (idpath fx)) (idpath fx)
    oE Build_Equiv _ _
      (moveR_Vp_p_inv (idpath fx) (idpath fx) (idpath fx) (idpath fx)) _).
  revert Habc Habd Hacd Hbcd Ht beta_t.
  revert beta_bc; equiv_intro (equiv_ap E 1 Hbc) ebc; destruct ebc.
  revert beta_bd; equiv_intro (equiv_ap E 1 Hbd) ebd; destruct ebd.
  revert beta_cd; equiv_intro (equiv_ap E 1 Hcd) ecd; destruct ecd.
  intros Habc Habd Hacd Hbcd Ht beta_t.
  cbn -[tetrahedron_prism] in beta_t.
  pose proof (@equiv_inj _ _ _ (isequiv_prism_triangleD_refl P fx)
    1 Hbcd beta_t) as ebcd.
  destruct ebcd.
  change (1 @ Hc = 1) in Habc.
  revert Hacd Ht.
  revert Habc.
  equiv_intro (equiv_path_inverse _ _ oE
    equiv_ap (equiv_concat_l 1%path 1%path) 1%path Hc) ec.
  destruct ec.
  intros Hacd Ht.
  change (1 @ Hd = 1) in Habd.
  revert Hacd Ht.
  revert Habd.
  equiv_intro (equiv_path_inverse _ _ oE
    equiv_ap (equiv_concat_l 1%path 1%path) 1%path Hd) ed.
  destruct ed.
  intros Hacd Ht.
  pose proof (equiv_inj (equiv_prism_refl 1 1) (x:=Hacd) (y:=1)
    (tetrahedron_prism_134 1 Hacd 1 Ht)) as eacd.
  rewrite eacd.
  reflexivity.
Defined.

Definition isinj_tetrajoin_rec_inv {A B C D P : Type}
  {F G : TetraJoin A B C D -> P}
  (h : TetraJoinRecPath (tetrajoin_rec_inv F) (tetrajoin_rec_inv G))
  : F == G.
Proof.
  set (Q := fun x => F x = G x).
  pose (h23 := fun b c =>
    transport_compose Q joinr (join12 b c) (th2 h b)
      @ transport_paths_FlFr' (tetrajoin23 b c)
          (th2 h b) (th3 h c) (th23 h b c)).
  pose (h24 := fun b d =>
    transport_compose Q joinr (join13 b d) (th2 h b)
      @ transport_paths_FlFr' (tetrajoin24 b d)
          (th2 h b) (th4 h d) (th24 h b d)).
  pose (h34 := fun c d =>
    transport_compose Q joinr (join23 c d) (th3 h c)
      @ transport_paths_FlFr' (tetrajoin34 c d)
          (th3 h c) (th4 h d) (th34 h c d)).
  pose (h234 := fun b c d => triangleD_reindex joinr Q (join123 b c d)
    (prism_triangleD (f:=F) (g:=G) (abc:=tetrajoin234 b c d)
      (th234 h b c d))).
  pose (H := trijoin_ind B C D (Q o joinr) (th2 h) (th3 h) (th4 h)
    h23 h24 h34 h234).
  snapply (Join_ind _ (th1 h) H).
  intro a.
  snapply trijoin_ind.
  - intro b; exact (transport_paths_FlFr' (tetrajoin12 a b)
      (th1 h a) (th2 h b) (th12 h a b)).
  - intro c; exact (transport_paths_FlFr' (tetrajoin13 a c)
      (th1 h a) (th3 h c) (th13 h a c)).
  - intro d; exact (transport_paths_FlFr' (tetrajoin14 a d)
      (th1 h a) (th4 h d) (th14 h a d)).
  - intros b c.
    exact (tetrajoin_recpath_cone F G a (th1 h a) H (join12 b c)
      (th12 h a b) (th13 h a c) (th23 h b c) (th123 h a b c)
      (trijoin_ind_beta_join12 _ _ _ _ _ _ _ _ b c)).
  - intros b d.
    exact (tetrajoin_recpath_cone F G a (th1 h a) H (join13 b d)
      (th12 h a b) (th14 h a d) (th24 h b d) (th124 h a b d)
      (trijoin_ind_beta_join13 _ _ _ _ _ _ _ _ b d)).
  - intros c d.
    exact (tetrajoin_recpath_cone F G a (th1 h a) H (join23 c d)
      (th13 h a c) (th14 h a d) (th34 h c d) (th134 h a c d)
      (trijoin_ind_beta_join23 _ _ _ _ _ _ _ _ c d)).
  - intros b c d.
    exact (isinj_tetrajoin_rec_inv_helper F G a (th1 h a) H (join123 b c d)
      (th12 h a b) (th13 h a c) (th14 h a d)
      (th23 h b c) (th24 h b d) (th34 h c d)
      (th123 h a b c) (th124 h a b d) (th134 h a c d) (th234 h b c d)
      (th1234 h a b c d)
      (trijoin_ind_beta_join12 _ _ _ _ _ _ _ _ b c)
      (trijoin_ind_beta_join13 _ _ _ _ _ _ _ _ b d)
      (trijoin_ind_beta_join23 _ _ _ _ _ _ _ _ c d)
      (trijoin_ind_beta_join123 _ _ _ _ _ _ _ _ b c d)).
Defined.

Ltac tetrajoin_face_ind f a b c d :=
  generalize_tetrajoin f a b c d; intro f; apply triangle_ind.

Ltac tetrajoin_edge_ind f a b c d :=
  generalize_tetrajoin f a b c d; intro f; apply paths_ind.

Ltac tetrajoin_prism_ind g h a b c d :=
  generalize_tetrajoin h a b c d;
  generalize_tetrajoin g a b c d;
  apply tetrahedron_prism_ind.

Ltac tetrajoin_face_prism_ind g h a b c d :=
  generalize_tetrajoin h a b c d;
  generalize_tetrajoin g a b c d;
  apply prism_ind.

Ltac tetrajoin_edge_square_ind g h a b c d :=
  generalize_tetrajoin h a b c d;
  generalize_tetrajoin g a b c d;
  apply square_ind.

Instance isgraph_tetrajoinrecdata (A B C D P : Type)
  : IsGraph (TetraJoinRecData A B C D P)
  := {| Hom := TetraJoinRecPath |}.

Instance is01cat_tetrajoinrecdata (A B C D P : Type)
  : Is01Cat (TetraJoinRecData A B C D P).
Proof.
  apply Build_Is01Cat.
  - intro f.
    snapply Build_TetraJoinRecPath.
    1-4: reflexivity.
    1-6: intros; exact (equiv_p1_1q 1).
    1-4: intros; apply prism_id.
    intros; apply tetrahedron_prism_id.
  - intros f1 f2 f3 k2 k1.
    snapply Build_TetraJoinRecPath; intros; cbn beta.
    + exact (th1 k1 a @ th1 k2 a).
    + exact (th2 k1 b @ th2 k2 b).
    + exact (th3 k1 c @ th3 k2 c).
    + exact (th4 k1 d @ th4 k2 d).
    + tetrajoin_edge_square_ind f3 k2 a b _X_ _X_.
      tetrajoin_edge_square_ind f2 k1 a b _X_ _X_.
      by tetrajoin_edge_ind f1 a b _X_ _X_.
    + tetrajoin_edge_square_ind f3 k2 a _X_ c _X_.
      tetrajoin_edge_square_ind f2 k1 a _X_ c _X_.
      by tetrajoin_edge_ind f1 a _X_ c _X_.
    + tetrajoin_edge_square_ind f3 k2 a _X_ _X_ d.
      tetrajoin_edge_square_ind f2 k1 a _X_ _X_ d.
      by tetrajoin_edge_ind f1 a _X_ _X_ d.
    + tetrajoin_edge_square_ind f3 k2 _X_ b c _X_.
      tetrajoin_edge_square_ind f2 k1 _X_ b c _X_.
      by tetrajoin_edge_ind f1 _X_ b c _X_.
    + tetrajoin_edge_square_ind f3 k2 _X_ b _X_ d.
      tetrajoin_edge_square_ind f2 k1 _X_ b _X_ d.
      by tetrajoin_edge_ind f1 _X_ b _X_ d.
    + tetrajoin_edge_square_ind f3 k2 _X_ _X_ c d.
      tetrajoin_edge_square_ind f2 k1 _X_ _X_ c d.
      by tetrajoin_edge_ind f1 _X_ _X_ c d.
    + tetrajoin_face_prism_ind f3 k2 a b c _X_.
      tetrajoin_face_prism_ind f2 k1 a b c _X_.
      by tetrajoin_face_ind f1 a b c _X_.
    + tetrajoin_face_prism_ind f3 k2 a b _X_ d.
      tetrajoin_face_prism_ind f2 k1 a b _X_ d.
      by tetrajoin_face_ind f1 a b _X_ d.
    + tetrajoin_face_prism_ind f3 k2 a _X_ c d.
      tetrajoin_face_prism_ind f2 k1 a _X_ c d.
      by tetrajoin_face_ind f1 a _X_ c d.
    + tetrajoin_face_prism_ind f3 k2 _X_ b c d.
      tetrajoin_face_prism_ind f2 k1 _X_ b c d.
      by tetrajoin_face_ind f1 _X_ b c d.
    + tetrajoin_prism_ind f3 k2 a b c d.
      tetrajoin_prism_ind f2 k1 a b c d.
      by tetrahedron_ind f1 a b c d.
Defined.

Instance is0gpd_tetrajoinrecdata (A B C D P : Type)
  : Is0Gpd (TetraJoinRecData A B C D P).
Proof.
  apply Build_Is0Gpd.
  intros f g h.
  snapply Build_TetraJoinRecPath; intros; cbn beta.
  - exact (th1 h a)^.
  - exact (th2 h b)^.
  - exact (th3 h c)^.
  - exact (th4 h d)^.
  - tetrajoin_edge_square_ind g h a b _X_ _X_.
    by tetrajoin_edge_ind f a b _X_ _X_.
  - tetrajoin_edge_square_ind g h a _X_ c _X_.
    by tetrajoin_edge_ind f a _X_ c _X_.
  - tetrajoin_edge_square_ind g h a _X_ _X_ d.
    by tetrajoin_edge_ind f a _X_ _X_ d.
  - tetrajoin_edge_square_ind g h _X_ b c _X_.
    by tetrajoin_edge_ind f _X_ b c _X_.
  - tetrajoin_edge_square_ind g h _X_ b _X_ d.
    by tetrajoin_edge_ind f _X_ b _X_ d.
  - tetrajoin_edge_square_ind g h _X_ _X_ c d.
    by tetrajoin_edge_ind f _X_ _X_ c d.
  - tetrajoin_face_prism_ind g h a b c _X_.
    by tetrajoin_face_ind f a b c _X_.
  - tetrajoin_face_prism_ind g h a b _X_ d.
    by tetrajoin_face_ind f a b _X_ d.
  - tetrajoin_face_prism_ind g h a _X_ c d.
    by tetrajoin_face_ind f a _X_ c d.
  - tetrajoin_face_prism_ind g h _X_ b c d.
    by tetrajoin_face_ind f _X_ b c d.
  - tetrajoin_prism_ind g h a b c d.
    by tetrahedron_ind f a b c d.
Defined.

Definition tetrajoinrecdata_0gpd (A B C D P : Type) : ZeroGpd
  := Build_ZeroGpd (TetraJoinRecData A B C D P) _ _ _.

(** ** Postcomposition as a functor to 0-groupoids *)

Instance is0functor_tetrajoinrecdata_fun {A B C D P Q : Type}
  (g : P -> Q) : Is0Functor (@tetrajoinrecdata_fun A B C D P Q g).
Proof.
  apply Build_Is0Functor.
  intros f1 f2 h.
  snapply Build_TetraJoinRecPath; intros; cbn.
  - exact (ap g (th1 h a)).
  - exact (ap g (th2 h b)).
  - exact (ap g (th3 h c)).
  - exact (ap g (th4 h d)).
  - exact ((ap_pp g _ _)^ @ ap (ap g) (th12 h a b) @ ap_pp g _ _).
  - exact ((ap_pp g _ _)^ @ ap (ap g) (th13 h a c) @ ap_pp g _ _).
  - exact ((ap_pp g _ _)^ @ ap (ap g) (th14 h a d) @ ap_pp g _ _).
  - exact ((ap_pp g _ _)^ @ ap (ap g) (th23 h b c) @ ap_pp g _ _).
  - exact ((ap_pp g _ _)^ @ ap (ap g) (th24 h b d) @ ap_pp g _ _).
  - exact ((ap_pp g _ _)^ @ ap (ap g) (th34 h c d) @ ap_pp g _ _).
  - tetrajoin_face_prism_ind f2 h a b c _X_.
    by tetrajoin_face_ind f1 a b c _X_.
  - tetrajoin_face_prism_ind f2 h a b _X_ d.
    by tetrajoin_face_ind f1 a b _X_ d.
  - tetrajoin_face_prism_ind f2 h a _X_ c d.
    by tetrajoin_face_ind f1 a _X_ c d.
  - tetrajoin_face_prism_ind f2 h _X_ b c d.
    by tetrajoin_face_ind f1 _X_ b c d.
  - tetrajoin_prism_ind f2 h a b c d.
    by tetrahedron_ind f1 a b c d.
Defined.

Instance is0functor_tetrajoinrecdata_0gpd (A B C D : Type)
  : Is0Functor (tetrajoinrecdata_0gpd A B C D).
Proof.
  apply Build_Is0Functor.
  intros P Q g.
  exact (Build_Fun01 (tetrajoinrecdata_fun g)).
Defined.

(** State composition separately so that the target universe need not contain the source or the four factors. *)
Definition tetrajoinrecdata_fun_compose {A B C D P Q R : Type}
  (g : Q -> R) (h : P -> Q) (f : TetraJoinRecData A B C D P)
  : TetraJoinRecPath (tetrajoinrecdata_fun (g o h) f)
      (tetrajoinrecdata_fun g (tetrajoinrecdata_fun h f)).
Proof.
  snapply Build_TetraJoinRecPath; intros; cbn.
  1-4: reflexivity.
  1-6: apply equiv_p1_1q, ap_compose.
  - by tetrajoin_face_ind f a b c _X_.
  - by tetrajoin_face_ind f a b _X_ d.
  - by tetrajoin_face_ind f a _X_ c d.
  - by tetrajoin_face_ind f _X_ b c d.
  - by tetrahedron_ind f a b c d.
Defined.

Instance is1functor_tetrajoinrecdata_0gpd (A B C D : Type)
  : Is1Functor (tetrajoinrecdata_0gpd A B C D).
Proof.
  apply Build_Is1Functor.
  - intros P Q g1 g2 h f; cbn in *.
    snapply Build_TetraJoinRecPath; intros; cbn.
    1-4: apply h.
    1-6: apply concat_Ap.
    + tetrajoin_face_ind f a b c _X_; cbn.
      by induction (h f).
    + tetrajoin_face_ind f a b _X_ d; cbn.
      by induction (h f).
    + tetrajoin_face_ind f a _X_ c d; cbn.
      by induction (h f).
    + tetrajoin_face_ind f _X_ b c d; cbn.
      by induction (h f).
    + tetrahedron_ind f a b c d; cbn.
      by induction (h f).
  - intros P f; cbn.
    snapply Build_TetraJoinRecPath; intros; cbn.
    1-4: reflexivity.
    1-6: apply equiv_p1_1q, ap_idmap.
    + by tetrajoin_face_ind f a b c _X_.
    + by tetrajoin_face_ind f a b _X_ d.
    + by tetrajoin_face_ind f a _X_ c d.
    + by tetrajoin_face_ind f _X_ b c d.
    + by tetrahedron_ind f a b c d.
  - intros P Q R g1 g2 f; cbn.
    exact (tetrajoinrecdata_fun_compose g2 g1 f).
Defined.

Definition tetrajoinrecdata_0gpd_fun (A B C D : Type) : Fun11 Type ZeroGpd
  := Build_Fun11 _ _ (tetrajoinrecdata_0gpd A B C D).

Definition tetrajoin_nattrans_recdata {A B C D J : Type}
  (f : TetraJoinRecData A B C D J)
  : NatTrans (opyon_0gpd J) (tetrajoinrecdata_0gpd_fun A B C D).
Proof.
  snapply Build_NatTrans.
  - rapply opyoneda_0gpd; exact f.
  - exact _.
Defined.

Definition tetrajoin_rec_inv_nattrans (A B C D : Type)
  : NatTrans (opyon_0gpd (TetraJoin A B C D))
      (tetrajoinrecdata_0gpd_fun A B C D)
  := tetrajoin_nattrans_recdata (tetrajoinrecdata_tetrajoin A B C D).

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

(** ** Coning a triple-join recursor *)

Local Definition ap_triangle_map_rebase {X Y Z : Type}
  (g : X -> Y) (h : Y -> Z)
  {b c d : X} {bc : b = c} {bd : b = d} {cd : c = d}
  (bcd : bc @ cd = bd)
  {qbc : g b = g c} {qbd : g b = g d} {qcd : g c = g d}
  (p : ap g bc = qbc) (q : ap g bd = qbd) (r : ap g cd = qcd)
  (qbcd : qbc @ qcd = qbd)
  (s : ap_triangle g bcd = (p @@ r) @ qbcd @ q^)
  : ap_triangle (h o g) bcd
    = ((ap_compose g h bc @ ap (ap h) p)
        @@ (ap_compose g h cd @ ap (ap h) r))
      @ ap_triangle h qbcd @ (ap_compose g h bd @ ap (ap h) q)^.
Proof.
  induction p, q, r.
  cbn in s.
  rewrite concat_1p, concat_p1 in s.
  revert qbcd s; apply paths_ind.
  revert c d bc bd cd bcd; napply triangle_ind.
  reflexivity.
Defined.

Local Definition functor_join_ap_joinr {A A' W P : Type}
  (f : A -> A') (g : W -> P) {b c : W} (bc : b = c)
  {qbc : g b = g c} (p : ap g bc = qbc)
  : ap (functor_join f g) (ap joinr bc) = ap joinr qbc
  := (ap_compose joinr (functor_join f g) bc)^
    @ (ap_compose g joinr bc @ ap (ap joinr) p).

(** Compatibility with the tetrahedral face follows by contracting an arbitrary source triangle, then using the binary join computation rule on its remaining radial edge. *)
Local Definition ap_tetrahedron_functor_join {A A' W P : Type}
  (f : A -> A') (g : W -> P) (a : A)
  {b c d : W} {bc : b = c} {bd : b = d} {cd : c = d}
  (bcd : bc @ cd = bd)
  {qbc : g b = g c} {qbd : g b = g d} {qcd : g c = g d}
  (p : ap g bc = qbc) (q : ap g bd = qbd) (r : ap g cd = qcd)
  (qbcd : qbc @ qcd = qbd)
  (s : ap_triangle g bcd = (p @@ r) @ qbcd @ q^)
  : tetrahedron_prism
    (ap_tetrahedron (functor_join f g) (tetrahedron_triangle_v a bcd))
    (tetrahedron_triangle_v (f a) qbcd)
    (equiv_p1_1q (functor_join_beta_jglue f g a b))
    (equiv_p1_1q (functor_join_beta_jglue f g a c))
    (equiv_p1_1q (functor_join_beta_jglue f g a d))
    (equiv_p1_1q (functor_join_ap_joinr f g bc p))
    (equiv_p1_1q (functor_join_ap_joinr f g bd q))
    (equiv_p1_1q (functor_join_ap_joinr f g cd r))
    (bundle_prism _ _ _ _ _ (TriJoin.ap_triangle_functor_join f g a bc qbc p))
    (bundle_prism _ _ _ _ _ (TriJoin.ap_triangle_functor_join f g a bd qbd q))
    (bundle_prism _ _ _ _ _ (TriJoin.ap_triangle_functor_join f g a cd qcd r))
    (bundle_prism _ _ _ _ _ (moveR_pM _ _ _
      (ap_triangle_compose_beta joinr (functor_join f g) bcd
        _ _ _ (ap_triangle joinr qbcd)
        (ap_triangle_map_rebase g joinr bcd p q r qbcd s)))).
Proof.
  revert c d bc bd cd bcd qbc qbd qcd p q r qbcd s.
  napply triangle_ind.
  intros qbc qbd qcd p q r qbcd s; cbn in p, q, r.
  induction p, q, r.
  revert s; equiv_intro (equiv_ap (equiv_concat_lr 1 1) 1 qbcd) sbcd.
  destruct sbcd.
  unfold functor_join_ap_joinr, TriJoin.ap_triangle_functor_join,
    ap_triangle_compose_beta, ap_triangle_map_rebase,
    ap_triangle_compose, tetrahedron_triangle_v, triangle_v.
  cbn -[tetrahedron_prism].
  set (F := functor_join f g).
  generalize (functor_join_beta_jglue f g a b).
  generalize (jglue (f a) (g b)).
  change (joinl (f a)) with (F (joinl a)).
  change (joinr (g b)) with (F (joinr b)).
  generalize (jglue a b); generalize (joinr (A:=A) b).
  intros y e; induction e.
  intros e' beta; cbn in beta; induction beta.
  reflexivity.
Defined.

Definition tetrajoinrecdata_join_trijoin {A A' B C D P : Type}
  (f : A -> A') (k : TriJoinRecData B C D P)
  : TetraJoinRecData A B C D (Join A' P)
  := Build_TetraJoinRecData
      (joinl o f) (joinr o j1 k) (joinr o j2 k) (joinr o j3 k)
      (fun a b => jglue (f a) (j1 k b))
      (fun a c => jglue (f a) (j2 k c))
      (fun a d => jglue (f a) (j3 k d))
      (fun b c => ap joinr (j12 k b c))
      (fun b d => ap joinr (j13 k b d))
      (fun c d => ap joinr (j23 k c d))
      (fun a b c => triangle_v (f a) (j12 k b c))
      (fun a b d => triangle_v (f a) (j13 k b d))
      (fun a c d => triangle_v (f a) (j23 k c d))
      (fun b c d => ap_triangle joinr (j123 k b c d))
      (fun a b c d => tetrahedron_triangle_v (f a) (j123 k b c d)).

Definition tetrajoin_rec_inv_functor_join_trijoin_rec {A A' B C D P : Type}
  (f : A -> A') (k : TriJoinRecData B C D P)
  : TetraJoinRecPath (tetrajoin_rec_inv (functor_join f (trijoin_rec k)))
      (tetrajoinrecdata_join_trijoin f k).
Proof.
  bundle_tetrajoinrecpath.
  - intros a b; exact (functor_join_beta_jglue f (trijoin_rec k) a (join1 b)).
  - intros a c; exact (functor_join_beta_jglue f (trijoin_rec k) a (join2 c)).
  - intros a d; exact (functor_join_beta_jglue f (trijoin_rec k) a (join3 d)).
  - intros b c; exact (functor_join_ap_joinr f (trijoin_rec k) (join12 b c)
      (trijoin_rec_beta_join12 k b c)).
  - intros b d; exact (functor_join_ap_joinr f (trijoin_rec k) (join13 b d)
      (trijoin_rec_beta_join13 k b d)).
  - intros c d; exact (functor_join_ap_joinr f (trijoin_rec k) (join23 c d)
      (trijoin_rec_beta_join23 k c d)).
  - intros a b c; exact (TriJoin.ap_triangle_functor_join f (trijoin_rec k) a
      (join12 b c) (j12 k b c) (trijoin_rec_beta_join12 k b c)).
  - intros a b d; exact (TriJoin.ap_triangle_functor_join f (trijoin_rec k) a
      (join13 b d) (j13 k b d) (trijoin_rec_beta_join13 k b d)).
  - intros a c d; exact (TriJoin.ap_triangle_functor_join f (trijoin_rec k) a
      (join23 c d) (j23 k c d) (trijoin_rec_beta_join23 k c d)).
  - intros b c d.
    exact (moveR_pM _ _ _ (ap_triangle_compose_beta joinr
      (functor_join f (trijoin_rec k)) (join123 b c d)
      _ _ _ (ap_triangle joinr (j123 k b c d))
      (ap_triangle_map_rebase (trijoin_rec k) joinr (join123 b c d)
        (trijoin_rec_beta_join12 k b c) (trijoin_rec_beta_join13 k b d)
        (trijoin_rec_beta_join23 k c d) (j123 k b c d)
        (trijoin_rec_beta_join123 k b c d)))).
  - intros a b c d.
    exact (ap_tetrahedron_functor_join f (trijoin_rec k) a (join123 b c d)
      (trijoin_rec_beta_join12 k b c) (trijoin_rec_beta_join13 k b d)
      (trijoin_rec_beta_join23 k c d) (j123 k b c d)
      (trijoin_rec_beta_join123 k b c d)).
Defined.

Definition functor_join_trijoin_rec {A A' B C D P : Type}
  (f : A -> A') (k : TriJoinRecData B C D P)
  : functor_join f (trijoin_rec k)
    == tetrajoin_rec (tetrajoinrecdata_join_trijoin f k).
Proof.
  refine (moveL_equiv_V_0gpd (tetrajoin_rec_inv_natequiv A B C D _) _).
  exact (tetrajoin_rec_inv_functor_join_trijoin_rec f k).
Defined.

(** ** Relabelling tetrahedral data *)

(** These operations act directly on all fifteen cells. They do not use any associativity or permutation maps between joins. *)
Definition tetrajoinrecdata_swap12 {A B C D P : Type}
  (f : TetraJoinRecData A B C D P) : TetraJoinRecData B A C D P.
Proof.
  snapply (Build_TetraJoinRecData (tj2 f) (tj1 f) (tj3 f) (tj4 f)
    (fun b a => (tj12 f a b)^) (tj23 f) (tj24 f)
    (tj13 f) (tj14 f) (tj34 f)).
  - intros b a c; exact (moveR_Vp _ _ _ (tj123 f a b c)^).
  - intros b a d; exact (moveR_Vp _ _ _ (tj124 f a b d)^).
  - exact (tj234 f).
  - exact (tj134 f).
  - intros b a c d; by tetrahedron_ind f a b c d.
Defined.

Instance is0functor_tetrajoinrecdata_swap12 (A B C D P : Type)
  : Is0Functor (@tetrajoinrecdata_swap12 A B C D P).
Proof.
  constructor; intros f g h.
  snapply Build_TetraJoinRecPath.
  - exact (th2 h).
  - exact (th1 h).
  - exact (th3 h).
  - exact (th4 h).
  - intros b a.
    tetrajoin_edge_square_ind g h a b _X_ _X_.
    apply concat_p1_1p.
  - exact (th23 h).
  - exact (th24 h).
  - exact (th13 h).
  - exact (th14 h).
  - exact (th34 h).
  - intros b a c.
    tetrajoin_face_prism_ind g h a b c _X_.
    by tetrajoin_face_ind f a b c _X_.
  - intros b a d.
    tetrajoin_face_prism_ind g h a b _X_ d.
    by tetrajoin_face_ind f a b _X_ d.
  - exact (th234 h).
  - exact (th134 h).
  - intros b a c d.
    tetrajoin_prism_ind g h a b c d.
    by tetrahedron_ind f a b c d.
Defined.

Definition tetrajoinrecdata_swap_pairs {A B C D P : Type}
  (f : TetraJoinRecData A B C D P) : TetraJoinRecData C D A B P.
Proof.
  snapply (Build_TetraJoinRecData (tj3 f) (tj4 f) (tj1 f) (tj2 f)
    (tj34 f) (fun c a => (tj13 f a c)^) (fun c b => (tj23 f b c)^)
    (fun d a => (tj14 f a d)^) (fun d b => (tj24 f b d)^) (tj12 f)).
  - intros c d a.
    exact (moveR_pV _ _ _ (moveL_Vp _ _ _ (tj134 f a c d))).
  - intros c d b.
    exact (moveR_pV _ _ _ (moveL_Vp _ _ _ (tj234 f b c d))).
  - intros c a b.
    exact (moveR_Vp _ _ _ (moveR_pV _ _ _ (tj123 f a b c)^)^).
  - intros d a b.
    exact (moveR_Vp _ _ _ (moveR_pV _ _ _ (tj124 f a b d)^)^).
  - intros c d a b; by tetrahedron_ind f a b c d.
Defined.

Instance is0functor_tetrajoinrecdata_swap_pairs (A B C D P : Type)
  : Is0Functor (@tetrajoinrecdata_swap_pairs A B C D P).
Proof.
  constructor; intros f g h.
  snapply Build_TetraJoinRecPath.
  - exact (th3 h).
  - exact (th4 h).
  - exact (th1 h).
  - exact (th2 h).
  - exact (th34 h).
  - intros c a.
    tetrajoin_edge_square_ind g h a _X_ c _X_.
    apply concat_p1_1p.
  - intros c b.
    tetrajoin_edge_square_ind g h _X_ b c _X_.
    apply concat_p1_1p.
  - intros d a.
    tetrajoin_edge_square_ind g h a _X_ _X_ d.
    apply concat_p1_1p.
  - intros d b.
    tetrajoin_edge_square_ind g h _X_ b _X_ d.
    apply concat_p1_1p.
  - exact (th12 h).
  - intros c d a.
    tetrajoin_face_prism_ind g h a _X_ c d.
    by tetrajoin_face_ind f a _X_ c d.
  - intros c d b.
    tetrajoin_face_prism_ind g h _X_ b c d.
    by tetrajoin_face_ind f _X_ b c d.
  - intros c a b.
    tetrajoin_face_prism_ind g h a b c _X_.
    by tetrajoin_face_ind f a b c _X_.
  - intros d a b.
    tetrajoin_face_prism_ind g h a b _X_ d.
    by tetrajoin_face_ind f a b _X_ d.
  - intros c d a b.
    tetrajoin_prism_ind g h a b c d.
    by tetrahedron_ind f a b c d.
Defined.

Definition tetrajoinrecdata_swap_pairs_nat {A B C D P Q : Type}
  (h : P -> Q) (f : TetraJoinRecData A B C D P)
  : TetraJoinRecPath (tetrajoinrecdata_fun h (tetrajoinrecdata_swap_pairs f))
      (tetrajoinrecdata_swap_pairs (tetrajoinrecdata_fun h f)).
Proof.
  bundle_tetrajoinrecpath.
  - reflexivity.
  - intros c a; exact (ap_V h (tj13 f a c)).
  - intros c b; exact (ap_V h (tj23 f b c)).
  - intros d a; exact (ap_V h (tj14 f a d)).
  - intros d b; exact (ap_V h (tj24 f b d)).
  - reflexivity.
  - intros c d a; by tetrajoin_face_ind f a _X_ c d.
  - intros c d b; by tetrajoin_face_ind f _X_ b c d.
  - intros c a b; by tetrajoin_face_ind f a b c _X_.
  - intros d a b; by tetrajoin_face_ind f a b _X_ d.
  - intros c d a b; by tetrahedron_ind f a b c d.
Defined.
