From HoTT Require Import Basics WildCat.Core WildCat.Equiv WildCat.Opposite.
From HoTT Require Import WildCat.NatTrans WildCat.FunctorCat.
From HoTT Require Import WildCat.Bifunctor WildCat.Monoidal.
From HoTT_Contrib.WildCat.Exchange Require Import PairMove.

(** * Storing both natural transformations

An exchange in [Fun01 A B] stores natural transformations in both directions, with pointwise cancellation 2-cells. In particular, naturality of the backward map is data, not something we must derive again when inverting. This is different from the two orientations of a single naturality square studied in [DualNat]. *)
Definition NatExchange {A B : Type} `{IsGraph A, Is1Cat B}
  (F G : A -> B) `{!Is0Functor F, !Is0Functor G}
  := Exchange (Build_Fun01 F) (Build_Fun01 G).

Section Opposites.
  Context {A B : Type} `{Is01Cat A, Is1Cat B}
    {F G : A -> B} `{!Is0Functor F, !Is0Functor G}.

  (** Pass from [Fun01 A B] to [Fun01 A^op B^op], not just to [(Fun01 A B)^op]. Each transformation takes its own opposite. *)
  Definition dual_nat (p : NatExchange F G)
    : NatExchange (A:=A^op) (B:=B^op) G F.
  Proof.
    snapply Build_Exchange.
    - exact (nattrans_op (F:=F) (G:=G) (out p)).
    - exact (nattrans_op (F:=G) (G:=F) (back p)).
    - exact (redo p).
    - exact (undo p).
  Defined.
End Opposites.

Section Naturality.
  Context {A B : Type} `{Is01Cat A, Is1Cat B}
    {F G : A -> B} `{!Is0Functor F, !Is0Functor G} (p : NatExchange F G).

  Definition backward_nat {a b : A} (f : a $-> b)
    : (back p : NatTrans G F) b $o fmap G f
      $== fmap F f $o (back p : NatTrans G F) a
    := isnat (back p : NatTrans G F) f.

  (** These conversions concern whole exchanges, including both naturality structures and both cancellation witnesses. *)
  Definition double_dual : dual_nat (dual_nat p) = p := idpath.
  Definition dual_swap_nat : dual_nat (swap p) = swap (dual_nat p) := idpath.
End Naturality.

(** ** Comparison with natural equivalences *)
Section Conversions.
  Context {A B : Type} `{Is01Cat A, HasEquivs B}
    {F G : A -> B} `{!Is0Functor F, !Is0Functor G}.

  Definition pack (e : NatEquiv F G) : NatExchange F G.
  Proof.
    snapply Build_Exchange.
    - exact (nattrans_natequiv e).
    - exact (nattrans_natequiv (natequiv_inverse e)).
    - intro a; exact (cate_issect (e a)).
    - intro a; exact (cate_isretr (e a)).
  Defined.

  Definition unpack (p : NatExchange F G) : NatEquiv F G
    := cate_adjointify (A:=Fun01 A B) (a:=Build_Fun01 F)
         (b:=Build_Fun01 G) (out p) (back p) (redo p) (undo p).
End Conversions.

Section Comparison.
  Context {A B : Type} `{Is01Cat A, HasEquivs B}
    {F G : A -> B} `{!Is0Functor F, !Is0Functor G}
    (e : NatEquiv F G) (p : NatExchange F G).

  (** [natequiv_op] alone is involutive. But [natequiv_inverse] constructs new naturality witnesses. The following failed [idpath] checks concern judgmental equality only, not the existence of paths. *)
  Definition natequiv_double_op : natequiv_op (natequiv_op e) = e := idpath.

  Goal natequiv_inverse (natequiv_inverse e) = e.
  Proof.
    Fail exact idpath.
  Abort.

  Goal natequiv_op (natequiv_inverse e) = natequiv_inverse (natequiv_op e).
  Proof.
    Fail exact idpath.
  Abort.

  (** Packing the inverse gets the expected forward transformation on the nose, but does not swap the entire exchange on the nose. *)
  Definition pack_inv_out : out (pack (natequiv_inverse e)) = back (pack e)
    := idpath.

  Goal pack (natequiv_inverse e) = swap (pack e).
  Proof.
    Fail exact idpath.
  Abort.

  Goal pack (unpack p) = p.
  Proof.
    Fail exact idpath.
  Abort.

  Goal unpack (pack e) = e.
  Proof.
    Fail exact idpath.
  Abort.

  (** Adjointification recovers both component arrows up to 2-cells. This does not recover the chosen naturality witnesses or establish an equivalence of the two record types. *)
  Definition roundtrip_out (a : A)
    : cate_fun (unpack p a) $== (out p : NatTrans F G) a.
  Proof.
    apply cate_buildequiv_fun.
  Defined.

  Definition roundtrip_back (a : A)
    : cate_fun (unpack p a)^-1$ $== (back p : NatTrans G F) a.
  Proof.
    apply cate_inv_adjointify.
  Defined.
End Comparison.

(** ** Left unitors

A left unitor points from [F unit] to the identity. Taking opposites reverses that direction, so one also needs to invert. With a pair we just swap the two stored transformations after taking opposites. *)
Section Unitor.
  Context {A : Type} `{Is1Cat A} (unit : A) (F : A -> A -> A)
    `{!Is0Bifunctor F}.

  Definition LeftPair := NatExchange (F unit) idmap.

  Definition left_pair_op (p : LeftPair)
    : NatExchange (F unit : A^op -> A^op) idmap
    := swap (dual_nat p).
End Unitor.

Section UnitorComparison.
  Context {A : Type} `{Is1Cat A} (unit : A) (F : A -> A -> A)
    `{!Is0Bifunctor F}.

  Definition double_left_pair_op (p : LeftPair unit F)
    : left_pair_op (A:=A^op) unit F (left_pair_op unit F p) = p
    := idpath.

  Context `{!HasEquivs A, !Is1Bifunctor F}.

  Goal forall p : LeftUnitor F unit,
    @left_unitor_op A^op _ _ _ _ _ F unit _ _
      (@left_unitor_op A _ _ _ _ _ F unit _ _ p) = p.
  Proof.
    intro p.
    Fail exact idpath.
  Abort.
End UnitorComparison.
