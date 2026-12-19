From HoTT Require Import Basics Types.Paths Types.Equiv Tactics.
From HoTT.Homotopy.Join Require Import Core TriJoin.
From HoTT.WildCat Require Import Core Universe ZeroGroupoid FunctorCat
  NatTrans Yoneda.

(** * The fourfold join *)

(** We describe the fourfold join by four vertices, six edges, four triangular faces, and a tetrahedral coherence. As in [TriJoin.v], this is structure on an iterated binary join, not a new higher inductive type.

For each [a : A], coning off the triangle in [TriJoin B C D] gives a tetrahedron in [TetraJoin A B C D]. A map to [P] sends these tetrahedra to tetrahedra in [P]. We use dependent induction to show that maps inducing the same data are homotopic. In [TetraJoinGrouping.v] we construct a map from the data by grouping the last two vertices into [Join C D]. Together these give [tetrajoin_rec_inv_natequiv], the equivalence of 0-groupoids between maps and tetrahedral data, natural in [P]. *)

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

(** Unlike [tetrajoin_rec], which takes symmetric data on all four faces, [tetrajoin_ind] uses a cone to organize the dependent transports. First lift the inner triple join on vertices 2, 3 and 4 to [P]. Then, for each [a : A], lift the cone from vertex 1 by induction on that triple join. The final [triangleD] in [cone a] expresses the tetrahedral coherence over the inner face. *)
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
  (* Contract the base triangle [bcd] to [b], leaving just one radial edge [jglue a b] to contract. *)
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
  (* The three edge beta witnesses now identify the base squares with reflexivity. Then [beta_t] does the same for the base prism [Hbcd]. *)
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
  (* The radial prisms [Habc] and [Habd] contract the squares [Hc] and [Hd]. The tetrahedral prism [Ht] then determines the remaining radial face prism [Hacd]. *)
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
  snapply (tetrajoin_ind Q (th1 h) (th2 h) (th3 h) (th4 h)
    h23 h24 h34 h234).
  - intros a b; exact (transport_paths_FlFr' (tetrajoin12 a b)
      (th1 h a) (th2 h b) (th12 h a b)).
  - intros a c; exact (transport_paths_FlFr' (tetrajoin13 a c)
      (th1 h a) (th3 h c) (th13 h a c)).
  - intros a d; exact (transport_paths_FlFr' (tetrajoin14 a d)
      (th1 h a) (th4 h d) (th14 h a d)).
  - intros a b c.
    napply (tetrajoin_recpath_cone F G a (th1 h a) _ (join12 b c)
      (th12 h a b) (th13 h a c) (th23 h b c) (th123 h a b c)).
    napply trijoin_ind_beta_join12.
  - intros a b d.
    napply (tetrajoin_recpath_cone F G a (th1 h a) _ (join13 b d)
      (th12 h a b) (th14 h a d) (th24 h b d) (th124 h a b d)).
    napply trijoin_ind_beta_join13.
  - intros a c d.
    napply (tetrajoin_recpath_cone F G a (th1 h a) _ (join23 c d)
      (th13 h a c) (th14 h a d) (th34 h c d) (th134 h a c d)).
    napply trijoin_ind_beta_join23.
  - intros a b c d.
    napply (isinj_tetrajoin_rec_inv_helper F G a (th1 h a) _ (join123 b c d)
      (th12 h a b) (th13 h a c) (th14 h a d)
      (th23 h b c) (th24 h b d) (th34 h c d)
      (th123 h a b c) (th124 h a b d) (th134 h a c d) (th234 h b c d)
      (th1234 h a b c d)).
    napply trijoin_ind_beta_join123.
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

(** ** Coning a triple-join recursor *)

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
