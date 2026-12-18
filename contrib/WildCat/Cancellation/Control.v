From HoTT Require Import Basics Types.Bool.
From HoTT.WildCat Require Import Core Opposite Equiv NatTrans Bifunctor
  Monoidal ZeroGroupoid.

(** * Reversing diagrams by cancellation *)

(** We compare two ways of keeping track of the reverse arrows of a diagram: supply them directly, or select them before composing equivalences. Neither changes [HasEquivs] or the hom types. *)

(** ** One-sided inverses *)

(** A retraction [r] of [f] here means just [r $o f $== Id _]. Such data compose in reverse order and are preserved by [fmap_retraction]. In the opposite category the same law says that [r] is a section of [f]. *)
Section Calculus.
  Context {A : Type} `{Is1Cat A} {a b c : A}.

  Definition retraction_comp {f : a $-> b} {g : b $-> c}
    {f' : b $-> a} {g' : c $-> b}
    (pf : f' $o f $== Id a) (pg : g' $o g $== Id b)
    : (f' $o g') $o (g $o f) $== Id a
    := cat_assoc _ _ _ $@ (f' $@L (cat_assoc_opp _ _ _
      $@ (pg $@R f) $@ cat_idl f)) $@ pf.

  (** Given a 2-cell between parallel composites, we need only a left inverse of the first and a right inverse of the second. The endpoints of the result are exactly the supplied arrows, with no conversion through a bundle. The result itself is a 2-cell, not a path or a judgmental equality. *)
  Definition reverse_diagram {f g : a $-> b} {f' g' : b $-> a}
    (p : f $== g) (pf : f' $o f $== Id a) (pg : g $o g' $== Id b)
    : f' $== g'
    := (cat_idr _)^$ $@ (f' $@L (pg^$ $@ (p^$ $@R g')))
        $@ cat_assoc_opp _ _ _ $@ (pf $@R g') $@ cat_idl _.

  Definition moveL_retraction {f : b $-> c} {r : c $-> b}
    {x : a $-> b} {y : a $-> c} (p : r $o f $== Id b)
    (q : f $o x $== y) : x $== r $o y
    := (cat_idl _)^$ $@ (p^$ $@R x) $@ cat_assoc _ _ _ $@ (r $@L q).
End Calculus.

Definition moveR_retraction {A : Type} `{Is1Cat A} {a b c : A}
  {f : a $-> b} {r : b $-> a} {x : b $-> c} {y : a $-> c}
  (p : f $o r $== Id b) (q : x $o f $== y) : x $== y $o r
  := moveL_retraction (A:=A^op) (a:=c) (b:=b) (c:=a)
       (f:=f) (r:=r) (x:=x) (y:=y) p q.

(** ** Monoidal examples *)

(** Compare [moveL_fmap01_braidL] and [moveL_fmap01_braidR] in [WildCat.Monoidal]. Mapping one instance of [braid_braid] suffices in each case. There is no need for [HasEquivs], [braide], or a comparison between bundled and unbundled maps. *)
Section MoveBraid.
  Context {A : Type} {F : A -> A -> A} `{SymmetricBraiding A F}.

  Definition move_left {a b c d : A} f (g : d $-> _)
    : fmap01 F a (braid b c) $o f $== g
      -> f $== fmap01 F a (braid c b) $o g
    := moveL_retraction (fmap_retraction (F a) _ _ (braid_braid c b)).

  Definition move_right {a b c d : A} f (g : _ $-> d)
    : f $o fmap01 F a (braid b c) $== g
      -> f $== g $o fmap01 F a (braid c b)
    := moveR_retraction (fmap_retraction (F a) _ _ (braid_braid b c)).
End MoveBraid.

(** As in [ismonoidal_op], the opposite associator and unitors come from the existing instances. We reverse the triangle and pentagon directly, composing just the cancellation laws needed on each side. This avoids comparing inverses of composites, but [IsMonoidal] itself still requires [HasEquivs]. *)
Definition dual_monoidal {A : Type} (tensor : A -> A -> A) (unit : A)
  `{IsMonoidal A tensor unit}
  : IsMonoidal A^op tensor unit.
Proof.
  snapply Build_IsMonoidal.
  1-5: exact _.
  - intros a b; unfold op in a, b; simpl.
    napply (reverse_diagram (cat_tensor_triangle_identity a b)).
    + rapply fmap_retraction. apply cate_issect.
    + napply retraction_comp.
      * rapply fmap_retraction. apply cate_isretr.
      * napply cate_isretr.
  - intros a b c d; unfold op in a, b, c, d; simpl.
    napply (reverse_diagram (cat_tensor_pentagon_identity a b c d)).
    + napply retraction_comp; napply cate_issect.
    + napply retraction_comp.
      * napply retraction_comp.
        -- rapply fmap_retraction. napply cate_isretr.
        -- napply cate_isretr.
      * rapply fmap_retraction. napply cate_isretr.
Defined.

(** Similarly, for [cat_symm_tensor_hexagon_inv_assoc] we still need to reassociate the composites, but never need to package a braid as an equivalence. *)
Definition inverse_hexagon
  {A : Type} {F : A -> A -> A} {unit : A}
  `{IsSymmetricMonoidal A F unit}
  : HexagonIdentityInverseAssoc F.
Proof.
  intros a b c.
  refine (cat_assoc _ _ _ $@ _ $@ cat_assoc_opp _ _ _).
  napply (reverse_diagram (cat_symm_tensor_hexagon a b c)).
  - napply retraction_comp.
    + rapply fmap_retraction. rapply braid_braid.
    + napply retraction_comp.
      * napply cate_issect.
      * rapply fmap_retraction. rapply braid_braid.
  - napply retraction_comp.
    + napply retraction_comp.
      * napply cate_isretr.
      * rapply braid_braid.
    + napply cate_isretr.
Defined.

(** ** Selecting the inverse before composing *)

(** Repackage [e] as a bi-invertible arrow, using the underlying map of the bundled [e^-1$] for both inverse witnesses. This is the arrow the opposite monoidal structure actually uses, not necessarily judgmentally [cate_inv' a b e]. *)
Definition select {A : Type} `{HasEquivs A} {a b : A}
  (e : a $<~> b) : @CatEquiv A _ _ _ _ (cat_hasequivs A) a b
  := @cate_adjointify A _ _ _ _ (cat_hasequivs A) a b e e^-1$
       (cate_isretr e) (cate_issect e).

(** Here and below, [idpath] checks conversion. A failed [exact idpath] only rules out that computation, not the existence of a path. *)
Section Computation.
  Context {A : Type} `{he : HasEquivs A} {a b c : A}
    (e : a $<~> b) (f : b $<~> c).

  (** For abstract [HasEquivs], [cate_inv_V] gives a 2-cell rather than a computation rule. Even rebuilding the inverse can change the map up to a 2-cell. *)
  Goal cate_fun (e^-1$)^-1$ = cate_fun e.
  Proof.
    Fail exact idpath.
  Abort.
  Goal cate_inv' a b e = cate_fun e^-1$.
  Proof.
    Fail exact idpath.
  Abort.

  (** Taking the opposite structure twice, in contrast, does compute. *)
  Definition op_op
    : @hasequivs_op A^op _ _ _ _ (@hasequivs_op A _ _ _ _ he) = he
    := idpath.

  (** After selection, the forward and reverse maps compute through inversion and composition. *)
  Definition front : cate_fun (select e) = cate_fun e := idpath.
  Definition back : cate_fun (select e)^-1$ = cate_fun e^-1$ := idpath.
  Definition twice : cate_fun ((select e)^-1$)^-1$ = cate_fun e := idpath.
  Definition compose_back : cate_fun (select f $oE select e)^-1$
    = cate_fun e^-1$ $o cate_fun f^-1$ := idpath.

  (** This does not recover the whole bundle by conversion. Selecting after inverting in the original structure is also too late. *)
  Goal ((select e)^-1$)^-1$ = select e.
  Proof.
    Fail exact idpath.
  Abort.
  Goal cate_fun (select e^-1$) ^-1$ = cate_fun e.
  Proof.
    Fail exact idpath.
  Abort.

  (** For mapping, choose bi-invertibles in the target as well. *)
  Context {B : Type} `{Is1Cat B} (F : A -> B)
    `{!Is0Functor F, !Is1Functor F}.
  Definition map_back : cate_fun (emap (H2:=cat_hasequivs B) F (select e))^-1$
    = fmap F e^-1$ := idpath.
End Computation.

(** We can now use [cate_inv2] directly on both monoidal diagrams. Compared with [dual_monoidal], we spell out the two composites instead of deriving their one-sided laws. Selection is local to these proofs; the result uses the original opposite structure. *)
Definition selected_monoidal {A : Type} (F : A -> A -> A) (unit : A)
  `{IsMonoidal A F unit}
  : IsMonoidal A^op F unit.
Proof.
  snapply Build_IsMonoidal.
  1-5: exact _.
  - intros a b; unfold op in a, b; simpl.
    exact (cate_inv2
      (e:=emap (H2:=cat_hasequivs A) (F a) (select (left_unitor b)))
      (f:=emap (H2:=cat_hasequivs A) (flip F b) (select (right_unitor a))
          $oE select (associator a unit b))
      (cat_tensor_triangle_identity a b)).
  - intros a b c d; unfold op in a, b, c, d; simpl.
    exact (cate_inv2
      (e:=select (associator (F a b) c d) $oE select (associator a b (F c d)))
      (f:=emap (H2:=cat_hasequivs A) (flip F d) (select (associator a b c))
          $oE select (associator a (F b c) d)
          $oE emap (H2:=cat_hasequivs A) (F a) (select (associator b c d)))
      (cat_tensor_pentagon_identity a b c d)).
Defined.

(** ** Limits of involutivity *)

(** Even when equivalences are just the arrows of a wild 1-groupoid, inversion computes to reversal, which is only involutive up to a 2-cell in general. *)
Section Arrows.
  Context {A : Type} `{Is1Gpd A} {a b : A} (f : a $-> b).

  Local Instance arrows_as_equivs : HasEquivs A.
  Proof.
    srapply Build_HasEquivs.
    - exact Hom.
    - exact (fun _ _ _ => Unit).
    - exact (fun _ _ => idmap).
    - exact (fun _ _ _ => tt).
    - exact (fun _ _ f _ => f).
    - intros; reflexivity.
    - exact (fun _ _ f => f^$).
    - intros; apply gpd_issect.
    - intros; apply gpd_isretr.
    - intros; exact tt.
  Defined.

  Let e : a $<~> b := f.
  Definition rev_is_inv : e^-1$ = f^$ :> (b $-> a) := idpath.
  Goal (e^-1$)^-1$ = e.
  Proof.
    Fail exact idpath.
  Abort.
  Definition rev2_weak : cate_fun (e^-1$)^-1$ $== f := gpd_rev_rev f.
End Arrows.

(** Here we prove an actual inequality. In a one-object example with Boolean arrows, every 2-cell type is [Unit], so even constant [false] works for composition and reversal. Reversing [true] twice gives [false]. This rules out a general path without an extra hypothesis such as [HasMorExt]. *)
Module Counterexample.
  Inductive Obj := obj.
  Local Instance graph : IsGraph Obj := Build_IsGraph Obj (fun _ _ => Bool).
  Local Instance cat : Is01Cat Obj.
  Proof.
    srapply Build_Is01Cat; intros; exact false.
  Defined.
  Local Instance rev : Is0Gpd Obj.
  Proof.
    constructor; intros; exact false.
  Defined.
  Local Instance two : Is2Graph Obj
    := fun _ _ => Build_IsGraph _ (fun _ _ => Unit).
  Local Instance one : Is1Cat Obj.
  Proof.
    snapply Build_Is1Cat.
    - intros; srapply Build_Is01Cat; intros; exact tt.
    - intros; constructor; intros; exact tt.
    - intros; constructor; intros; exact tt.
    - intros; constructor; intros; exact tt.
    - intros; exact tt.
    - intros; exact tt.
    - intros; exact tt.
    - intros; exact tt.
  Defined.
  Local Instance grp : Is1Gpd Obj.
  Proof.
    constructor; intros; exact tt.
  Defined.
  Definition t : obj $-> obj := true.
  Definition weak : (t^$)^$ $== t := gpd_rev_rev t.
  Definition not_strong : ~ ((t^$)^$ = t) := false_ne_true.
End Counterexample.

(** In [ZeroGpd] the default bi-invertible structure makes the whole family of component maps compute after double inversion. But [natequiv_inverse] rebuilds the naturality cells; neither these cells nor the full natural equivalence are recovered by conversion. *)
Section Natural.
  Context {A : Type} `{IsGraph A} {F G : A -> ZeroGpd}
    `{!Is0Functor F, !Is0Functor G} (alpha : NatEquiv F G).
  Let beta := natequiv_inverse (natequiv_inverse alpha).
  Definition component (a : A) : cate_fun (beta a) = cate_fun (alpha a) := idpath.
  Definition family : (fun a => cate_fun (beta a)) = (fun a => cate_fun (alpha a))
    := idpath.

  Goal forall (a b : A) (f : a $-> b),
      isnat_natequiv beta f = isnat_natequiv alpha f.
  Proof.
    intros. Fail exact idpath.
  Abort.
  Goal beta = alpha.
  Proof.
    Fail exact idpath.
  Abort.
End Natural.
