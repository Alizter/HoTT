From HoTT Require Import Basics WildCat.Core WildCat.Opposite.
From HoTT Require Import WildCat.Bifunctor WildCat.Monoidal.

(** * Moving a chosen pair of inverse arrows across a diagram

An [Exchange] remembers both arrows and both cancellation witnesses. It does not ask for [HasEquivs], choose a preferred direction, or impose a triangle identity. The point of storing both directions is to be able to exchange them without reconstructing any of the data. *)

Record Exchange {A : Type} `{Is1Cat A} (x y : A) := {
  out : x $-> y;
  back : y $-> x;
  undo : back $o out $== Id x;
  redo : out $o back $== Id y;
}.

Arguments out {_ _ _ _ _ _ _} _.
Arguments back {_ _ _ _ _ _ _} _.
Arguments undo {_ _ _ _ _ _ _} _.
Arguments redo {_ _ _ _ _ _ _} _.

Section Exchange.
  Context {A : Type} `{Is1Cat A} {x y z : A}.

  (** [swap] exchanges the arrows in [A]. In [A^op] the same arrows already go the other way, so [dual] exchanges only the two witnesses. *)
  Definition swap (e : Exchange x y) : Exchange y x
    := {| out := back e; back := out e; undo := redo e; redo := undo e |}.

  Definition dual (e : Exchange x y) : Exchange (A:=A^op) y x.
  Proof.
    snapply Build_Exchange.
    - exact (out e).
    - exact (back e).
    - exact (redo e).
    - exact (undo e).
  Defined.

  Definition map_ex {B : Type} `{Is1Cat B} (K : A -> B)
    `{!Is0Functor K, !Is1Functor K} (e : Exchange x y)
    : Exchange (K x) (K y)
    := {| out := fmap K (out e); back := fmap K (back e);
          undo := fmap_retraction K _ _ (undo e);
          redo := fmap_retraction K _ _ (redo e) |}.

  (** For a single move we need only a retraction: insert [r $o s] in front of [f], reassociate and use the given 2-cell. *)
  Definition move_retraction (s : x $-> y) (r : y $-> x)
    (u : r $o s $== Id x) {f : z $-> x} {g : z $-> y}
    (p : s $o f $== g) : f $== r $o g
    := (cat_idl _)^$ $@ (u^$ $@R _) $@ cat_assoc _ _ _ $@ (_ $@L p).

  Definition move_left (e : Exchange x y) {f : z $-> x} {g : z $-> y}
    : out e $o f $== g -> f $== back e $o g
    := move_retraction _ _ (undo e).
End Exchange.

(** The other move uses [redo], by the very same argument in [A^op]. *)
Definition move_right {A : Type} `{Is1Cat A} {x y z : A}
  (e : Exchange x y) {f : y $-> z} {g : x $-> z}
  : f $o out e $== g -> f $== g $o back e
  := move_left (A:=A^op) (x:=y) (y:=x) (z:=z) (dual e).

(** These [idpath] tests compare whole records, including the 2-cells. *)
Section Conversion.
  Context {A B : Type} `{Is1Cat A, Is1Cat B} (K : A -> B)
    `{!Is0Functor K, !Is1Functor K} {x y : A} (e : Exchange x y).

  Definition swap_swap : swap (swap e) = e := idpath.
  Definition dual_dual : dual (dual e) = e := idpath.
  Definition dual_swap : dual (swap e) = swap (dual e) := idpath.
  Definition map_swap : map_ex K (swap e) = swap (map_ex K e) := idpath.
  Definition map_dual
    : map_ex (A:=A^op) (B:=B^op) K (dual e) = dual (map_ex K e)
    := idpath.
End Conversion.

(** ** Moving a braid under two tensor factors

The pentagon proof in [WildCat.MonoidalTwistConstruction] moves a braid on the two innermost factors of a right-associated fourfold tensor. These are the two [moveL_fmap01_fmap01_braid] cases of [WildCat.Monoidal], using just the symmetric braiding, not a choice of equivalences. *)
Section Braid.
  Context {A : Type} {F : A -> A -> A} `{SymmetricBraiding A F}.

  Definition braid_ex (c d : A) : Exchange (F c d) (F d c)
    := {| out := braid c d; back := braid d c;
          undo := braid_braid d c; redo := braid_braid c d |}.

  Definition braid_swap (c d : A) : swap (braid_ex c d) = braid_ex d c
    := idpath.

  Definition move_braid_left {a b c d e : A} f (g : e $-> _)
    : fmap01 F a (fmap01 F b (braid c d)) $o f $== g
      -> f $== fmap01 F a (fmap01 F b (braid d c)) $o g
    := move_left (map_ex (F a) (map_ex (F b) (braid_ex c d))).

  Definition move_braid_right {a b c d e : A} f (g : _ $-> e)
    : f $o fmap01 F a (fmap01 F b (braid c d)) $== g
      -> f $== g $o fmap01 F a (fmap01 F b (braid d c))
    := move_right (map_ex (F a) (map_ex (F b) (braid_ex c d))).

  (** Control: just map the required cancellation twice. The resulting function on 2-cells is judgmentally the same as the bundled version. Bundling buys reuse in both directions, not a stronger cancellation principle. *)
  Definition move_braid_retraction {a b c d e : A} f (g : e $-> _)
    : fmap01 F a (fmap01 F b (braid c d)) $o f $== g
      -> f $== fmap01 F a (fmap01 F b (braid d c)) $o g
    := move_retraction _ _ (fmap_retraction (F a) _ _
         (fmap_retraction (F b) _ _ (braid_braid d c))).

  Definition move_braid_comparison {a b c d e : A}
    (f : e $-> F a (F b (F c d))) (g : e $-> F a (F b (F d c)))
    : move_braid_left f g = move_braid_retraction f g
    := idpath.
End Braid.

(** ** Moving a twist

The twist construction also swaps the first two factors of a right-associated triple. Only the involution law is needed for its four movement proofs, not naturality or the coherence axioms of the construction. *)
Section Twist.
  Context {A : Type} `{Is1Cat A} {F : A -> A -> A}
    `{!Is0Bifunctor F, !Is1Bifunctor F}
    (twist : forall a b c, F a (F b c) $-> F b (F a c))
    (twist_twist : forall a b c, twist a b c $o twist b a c $== Id _).

  Definition twist_ex a b c : Exchange (F a (F b c)) (F b (F a c))
    := {| out := twist a b c; back := twist b a c;
          undo := twist_twist b a c; redo := twist_twist a b c |}.

  Definition move_twist_left {a b c d} f (g : d $-> _)
    : twist a b c $o f $== g -> f $== twist b a c $o g
    := move_left (twist_ex a b c).

  Definition move_twist_right {a b c d} f (g : _ $-> d)
    : f $o twist a b c $== g -> f $== g $o twist b a c
    := move_right (twist_ex a b c).

  Definition move_fmap01_twist_left {a b c d e} f (g : e $-> _)
    : fmap01 F a (twist b c d) $o f $== g
      -> f $== fmap01 F a (twist c b d) $o g
    := move_left (map_ex (F a) (twist_ex b c d)).

  Definition move_fmap01_twist_right {a b c d e} f (g : _ $-> e)
    : f $o fmap01 F a (twist b c d) $== g
      -> f $== g $o fmap01 F a (twist c b d)
    := move_right (map_ex (F a) (twist_ex b c d)).

  (** The first two moves after reassociating in [pentagon_twist]. We check this fragment, not the whole pentagon. *)
  Definition move_braid_twist `{!SymmetricBraiding F}
    {a b c d e : A} f (g : _ $-> e)
    : f $o fmap01 F a (fmap01 F b (braid d c)) $o fmap01 F a (twist d b c)
      $== g -> f $== g $o fmap01 F a (twist b d c)
                       $o fmap01 F a (fmap01 F b (braid c d)).
  Proof.
    intro p.
    apply move_braid_right.
    apply move_fmap01_twist_right.
    exact p.
  Defined.
End Twist.
