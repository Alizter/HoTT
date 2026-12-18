From HoTT Require Import Basics Types.Universe Types.Bool Types.Unit.
From HoTT.WildCat Require Import Core Induced Equiv Universe NatTrans
  EquivGpd UnitCat.

(** * Strict reversal by swapping the legs of a span *)

(** Rather than store triangle identities, present a reversible arrow by a span [a <- m -> b]. Store both directions of evaluation, each with a path to the prescribed composite, not just a wild 2-cell. Each [Chosen] is contractible, but the choice of [m] and the first leg need not be. *)
Definition Chosen {T : Type} (x : T) := {y : T & x = y}.

Section Spans.
  Context {A : Type} `{Is0Gpd A}.

  Definition Span (a b : A)
    := {m : A & {u : m $-> a & {v : m $-> b &
         Chosen (v $o u^$) * Chosen (u $o v^$)}}}.

  Definition forward {a b} (x : Span a b) : a $-> b := (fst x.2.2.2).1.
  Definition backward {a b} (x : Span a b) : b $-> a := (snd x.2.2.2).1.

  Definition swap {a b} (x : Span a b) : Span b a
    := (x.1; x.2.2.1; x.2.1; (snd x.2.2.2, fst x.2.2.2)).

  Definition via {a b m : A} (u : m $-> a) (v : m $-> b) : Span a b
    := (m; u; v; ((_; 1), (_; 1))).

  Definition identity (a : A) : Span a a := via (Id a) (Id a).

  (** Use the middle object of a composable pair as the new apex. This treats the two inputs symmetrically, without any laws for reversal in [A]. *)
  Definition compose_span {a b c} (y : Span b c) (x : Span a b) : Span a c
    := via (backward x) (forward y).

  Context {a b c : A}.

  Definition swap_swap (x : Span a b) : swap (swap x) = x := idpath.
  Definition swap_identity : swap (identity a) = identity a := idpath.
  Definition swap_compose (y : Span b c) (x : Span a b)
    : swap (compose_span y x) = compose_span (swap x) (swap y) := idpath.
End Spans.

(** ** Evaluation in a wild 1-groupoid *)

Section Evaluation.
  Context {A : Type} `{Is1Gpd A}.

  Definition reverse_forward {a b} (x : Span a b)
    : (forward x)^$ $== backward x.
  Proof.
    destruct x as [m [u [v [[f p] [g q]]]]].
    destruct p, q.
    exact (gpd_rev_pp v u^$ $@ (gpd_rev_rev u $@R v^$)).
  Defined.

  Definition forward_identity (i : A) : forward (identity i) $== Id i
    := gpd_isretr (Id i).

  Context {a b c : A}.

  Definition forward_compose (y : Span b c) (x : Span a b)
    : forward (compose_span y x) $== forward y $o forward x
    := forward y $@L reverse_forward (swap x).

  Definition backward_forward (x : Span a b)
    : backward x $o forward x $== Id a
    := ((reverse_forward x)^$ $@R forward x) $@ gpd_issect (forward x).

  Definition embed (f : a $-> b) : Span a b := via (Id a) f.

  Definition forward_embed (f : a $-> b) : forward (embed f) $== f
    := (f $@L gpd_rev_1) $@ cat_idr f.
End Evaluation.

(** ** When is evaluation an equivalence of types? *)

Section Comparison.
  Context {A : Type} `{Is1Gpd A, !HasMorExt A} {a b : A}.

  (** With morphism extensionality, contractibility of the arrows into [a] with varying source suffices for every target [b]. After eliminating the two choices of composites, contract the first leg to [Id a]. *)
  Definition equiv_forward (based : Contr {m : A & m $-> a})
    : Span a b <~> (a $-> b).
  Proof.
    refine (equiv_adjointify forward embed
      (fun f => path_hom (forward_embed f)) _).
    intros [m [u [v [[f p] [g q]]]]].
    destruct p, q.
    change (embed (forward (via u v)) = via u v).
    revert v.
    refine (transport (fun z : {m : A & m $-> a} =>
      forall v : z.1 $-> b, embed (forward (via z.2 v)) = via z.2 v)
      (@path_contr {m : A & m $-> a} based
        (exist (fun m => m $-> a) a (Id a)) (exist (fun m => m $-> a) m u)) _).
    intro v. exact (ap embed (path_hom (forward_embed v))).
  Defined.

  (** Conversely, equivalence on endomorphisms alone forces this contractibility: [via u u] and [identity a] both evaluate to the identity up to a 2-cell. *)
  Definition contr_based_of_isequiv_forward
    (e : IsEquiv (forward (a:=a) (b:=a))) : Contr {m : A & m $-> a}.
  Proof.
    srapply Build_Contr.
    - exists a. exact (Id a).
    - intros [m u].
      refine (ap (fun x : Span a a => exist (fun m => m $-> a) x.1 x.2.1)
        (equiv_inj (forward (a:=a) (b:=a)) (x:=identity a) (y:=via u u) _)).
      exact (path_hom (forward_identity a $@ (gpd_isretr u)^$)).
  Defined.

  (** Morphism extensionality alone also lets us store the expected composites directly, making evaluation preserve composition by conversion without losing strict reversal. [Fail] only tests conversion with [idpath]; it does not prove inequality. *)
  Definition strict_compose {i j k : A} (y : Span j k) (x : Span i j)
    : Span i k
    := (j; backward x; forward y;
        ((forward y $o forward x; path_hom (forward_compose y x)),
         (backward x $o backward y;
          path_hom (forward_compose (swap x) (swap y))))).

  Definition swap_strict_compose {c} (y : Span b c) (x : Span a b)
    : swap (strict_compose y x) = strict_compose (swap x) (swap y) := idpath.
  Definition forward_strict_compose {c} (y : Span b c) (x : Span a b)
    : forward (strict_compose y x) = forward y $o forward x := idpath.
  Fail Definition forward_compose_conversion {c} (y : Span b c) (x : Span a b)
    : forward (compose_span y x) = forward y $o forward x := idpath.
End Comparison.

(** In the core of types, univalence supplies contractibility of based equivalences and implies function extensionality. No truncation bound on [X] or [Y] is needed. *)
Section Types.
  Context `{Univalence} (X Y : Type).

  Definition contr_based_type : Contr {m : core Type & m $-> Build_core X}.
  Proof.
    refine (contr_equiv' {T : Type & T <~> X} _).
    snapply equiv_adjointify.
    - intros [T e]. exists (Build_core T). exact e.
    - intros [T e]. exists (uncore T). exact e.
    - reflexivity.
    - reflexivity.
  Defined.

  Definition equiv_span_type
    : Span (Build_core X) (Build_core Y) <~> (X <~> Y)
    := equiv_forward contr_based_type.
End Types.

(** ** A wild 1-groupoid of spans *)

(** Keep the original objects and use spans as arrows. A 2-cell sees only the forward evaluations. Thus we can lift the laws along evaluation even when it is not an equivalence of types. *)
Record Wrap (A : Type) := wrap { obj : A }.
Arguments obj {_} _.
Arguments wrap {_} _.

Section Structure.
  Context {A : Type} `{Is1Gpd A}.

  Local Instance graph : IsGraph (Wrap A)
    := Build_IsGraph _ (fun a b => Span (obj a) (obj b)).
  Local Instance comp : Is01Cat (Wrap A)
    := Build_Is01Cat _ _ (fun a => identity (obj a))
         (fun _ _ _ => compose_span).
  Local Instance rev : Is0Gpd (Wrap A)
    := Build_Is0Gpd _ _ _ (fun _ _ => swap).
  Local Instance graph2 : Is2Graph (Wrap A)
    := fun a b => isgraph_induced (forward (a:=obj a) (b:=obj b)).

  Local Instance cat : Is1Cat (Wrap A).
  Proof.
    snapply Build_Is1Cat.
    - intros a b. exact (is01cat_induced (forward (a:=obj a) (b:=obj b))).
    - intros a b. exact (is0gpd_induced (forward (a:=obj a) (b:=obj b))).
    - intros a b c h. constructor. intros f g p.
      exact (forward_compose h f $@ (forward h $@L p)
        $@ (forward_compose h g)^$).
    - intros a b c h. constructor. intros f g p.
      change (forward f $== forward g) in p.
      exact (forward_compose f h $@ (p $@R forward h)
        $@ (forward_compose g h)^$).
    - intros a b c d f g h.
      exact (forward_compose (compose_span h g) f
        $@ (forward_compose h g $@R forward f)
        $@ cat_assoc _ _ _ $@ (forward h $@L (forward_compose g f)^$)
        $@ (forward_compose h (compose_span g f))^$).
    - intros a b c d f g h.
      exact (forward_compose h (compose_span g f)
        $@ (forward h $@L forward_compose g f)
        $@ cat_assoc_opp _ _ _ $@ ((forward_compose h g)^$ $@R forward f)
        $@ (forward_compose (compose_span h g) f)^$).
    - intros a b f.
      exact (forward_compose (identity _) f
        $@ (forward_identity _ $@R forward f) $@ cat_idl (forward f)).
    - intros a b f.
      exact (forward_compose f (identity _)
        $@ (forward f $@L forward_identity _) $@ cat_idr (forward f)).
  Defined.

  Local Instance gpd : Is1Gpd (Wrap A).
  Proof.
    snapply Build_Is1Gpd.
    - intros a b f.
      exact (forward_compose (swap f) f $@ backward_forward f
        $@ (forward_identity _)^$).
    - intros a b f.
      exact (forward_compose f (swap f) $@ backward_forward (swap f)
        $@ (forward_identity _)^$).
  Defined.

  Local Instance forget0 : Is0Functor (@obj A)
    := Build_Is0Functor (@obj A) (fun a b => forward (a:=obj a) (b:=obj b)).

  Local Instance forget1 : Is1Functor (@obj A).
  Proof.
    snapply Build_Is1Functor.
    - intros a b f g p. exact p.
    - intro a. exact (forward_identity _).
    - intros a b c f g. exact (forward_compose g f).
  Defined.

  Local Instance hom_forget (a b : Wrap A)
    : Is0Functor (fmap (@obj A) (a:=a) (b:=b)).
  Proof.
    constructor. intros f g p. exact p.
  Defined.

  (** On hom 0-groupoids, split essential surjectivity and reflection of 2-cells need neither morphism extensionality nor contractible based arrows. Compare [equiv_forward]. *)
  Definition issurjinj_forget (a b : Wrap A)
    : IsSurjInj (fmap (@obj A) (a:=a) (b:=b)).
  Proof.
    constructor.
    - intro f. exists (embed f). exact (forward_embed f).
    - intros f g p. exact p.
  Defined.

  Definition hasmorext_wrap `{!HasMorExt A}
    (based : forall a, Contr {m : A & m $-> a}) : HasMorExt (Wrap A).
  Proof.
    intros a b f g.
    snapply isequiv_homotopic.
    - exact (GpdHom_path o ap (x:=f) (y:=g)
        (equiv_forward (b:=obj b) (based (obj a)))).
    - rapply isequiv_compose.
      exact (isequiv_Htpy_path (obj a) (obj b) (forward f) (forward g)).
    - intro p. destruct p. reflexivity.
  Defined.

  (** In [ptransformation_inverse] the usual corrections for reversing composition and double reversal now disappear. The basepoint 2-cell still has to be reversed, so this does not give strict involutivity of the whole pointed transformation. *)
  Definition pointed_inverse {B : Type}
    `{Is1Cat B, IsPointed B, IsPointed (Wrap A)}
    (F G : B -->* Wrap A) (h : F $=>* G) : G $=>* F
    := (fun x => (h.1 x)^$; gpd_rev2 h.2).

  Fail Definition pointed_inverse_twice {B : Type}
    `{Is1Cat B, IsPointed B, IsPointed (Wrap A)}
    (F G : B -->* Wrap A) (h : F $=>* G)
    : pointed_inverse G F (pointed_inverse F G h) = h := idpath.

  Definition reverse_composite {a b c : Wrap A} (x : a $-> b) (y : b $-> c)
    : (y $o x)^$ = x^$ $o y^$ := idpath.
  Fail Definition left_unit {a b : Wrap A} (x : a $-> b)
    : Id b $o x = x := idpath.
  Fail Definition reverse_twice_2cell {a b : Wrap A} {x y : a $-> b}
    (p : x $== y) : (p^$)^$ = p := idpath.
End Structure.

(** ** A counterexample to preservation of morphism extensionality *)

(** In the indiscrete groupoid on [Bool], all arrows and 2-cells have type [Unit]. Spans with different apices are related by a 2-cell but cannot be equal. Unlike the conversion tests, the two negations below are proved. *)
Section Cost.
  Local Instance unitext : HasMorExt Unit.
  Proof.
    intros a b f g. apply isequiv_contr_contr.
  Defined.

  Definition trivial : Bool -> Unit := fun _ => tt.
  Local Instance bgraph : IsGraph Bool := isgraph_induced trivial.
  Local Instance bcat0 : Is01Cat Bool := is01cat_induced trivial.
  Local Instance bgpd0 : Is0Gpd Bool := is0gpd_induced trivial.
  Local Instance bgraph2 : Is2Graph Bool := is2graph_induced trivial.
  Local Instance bcat : Is1Cat Bool := is1cat_induced trivial.
  Local Instance bgpd : Is1Gpd Bool.
  Proof.
    constructor; intros; exact tt.
  Defined.
  Local Instance bext : HasMorExt Bool := hasmorext_induced trivial.

  Definition not_isequiv_forward : ~ IsEquiv (forward (a:=true) (b:=true)).
  Proof.
    intro e. pose (k := contr_based_of_isequiv_forward e).
    apply false_ne_true.
    exact (ap pr1 (@path_contr {m : Bool & m $-> true} k
      (false; tt) (true; tt))).
  Defined.

  Local Existing Instances graph comp rev graph2 cat gpd.

  Definition not_hasmorext_wrap : ~ HasMorExt (Wrap Bool).
  Proof.
    intro e.
    pose (x := via (a:=true) (b:=true) (m:=false) tt tt).
    exact (false_ne_true (ap (fun z : Span true true => z.1)
      (path_hom (a:=wrap true) (b:=wrap true) (f:=x) (g:=identity true) tt))).
  Defined.
End Cost.
