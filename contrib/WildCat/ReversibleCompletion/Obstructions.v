Require Import HoTT.Basics HoTT.Types.Bool.
From HoTT.WildCat Require Import Core Equiv FunctorCat Graph ZeroGroupoid.
From HoTT_Contrib.WildCat.ReversibleCompletion Require Import Completion.

(** * Boolean counterexamples to stronger completion laws *)

(** ** Projection loses information *)

(** Take one object with Boolean loops, composed by exclusive or. Even with involutive reversal in the source, the two entries of a completed loop can disagree. *)
Module BooleanLoops.
  Local Instance graph_bit : IsGraph Unit := {| Hom _ _ := Bool |}.
  Local Instance cat_bit : Is01Cat Unit.
  Proof.
    constructor.
    - intro; exact false.
    - intros a b c x y; exact (if x then negb y else y).
  Defined.
  Local Instance gpd_bit : Is0Gpd Unit.
  Proof.
    constructor; intros a b p; exact p.
  Defined.

  Definition bad : rev tt $== rev tt := (false, true).

  Example no_rev : fmap out (bad^$) <> (fmap out bad)^$
    := true_ne_false.
  Example no_section : bad <> fmap rev (fmap out bad)
    := fun e => true_ne_false (ap snd e).
  Example no_cancel : bad $@ bad^$ <> Id (rev tt)
    := fun e => true_ne_false (ap fst e).

  (** Not even a different map could give an equivalence of these hom types: three distinct pairs cannot have distinct Boolean images. *)
  Example no_equiv : ~ ((rev tt $== rev tt) <~> (tt $== tt)).
  Proof.
    intro e.
    assert (hne : forall x y z : Bool, x <> y -> x <> z -> y <> z -> Empty).
    { intros [] [] [] xy xz yz;
        first [exact (xy idpath) | exact (xz idpath) | exact (yz idpath)]. }
    apply (hne (e (true, true)) (e (true, false)) (e (false, false))).
    - intro p; exact (true_ne_false (ap snd (equiv_inj e p))).
    - intro p; exact (true_ne_false (ap fst (equiv_inj e p))).
    - intro p; exact (true_ne_false (ap fst (equiv_inj e p))).
  Defined.

  (** [D_comp] is about composing graph maps. Applying [D] to a graph map that sends every loop to [true] does not make it preserve composition of loops. *)
  Definition loops := Build_ZeroGpd Unit graph_bit cat_bit gpd_bit.
  Definition all_true : loops $-> loops
    := Build_Fun01' (fun x : loops => x) (fun _ _ _ => true).

  Example no_map_comp
    : let f : Fun01 (D loops) (D loops) := fmap D all_true in
      fmap f (bad $@ bad) <> fmap f bad $@ fmap f bad
    := fun e => true_ne_false (ap fst e).
End BooleanLoops.

(** ** No choice of action on single transformations fixes postwhiskering *)

(** Give every hom type two elements. The graph map [K] fixes both constant maps and the transformation [alpha] between them, but negates every arrow in the return direction. A postwhiskering law would force the second component of the lifted [alpha] to be a fixed point of negation. *)
Module BooleanArrows.
  Local Instance graph_bits : IsGraph Bool := {| Hom _ _ := Bool |}.
  Local Instance cat_bits : Is01Cat Bool.
  Proof.
    constructor.
    - intro; exact false.
    - intros a b c p q; exact p.
  Defined.
  Local Instance gpd_bits : Is0Gpd Bool.
  Proof.
    constructor; intros a b p; exact p.
  Defined.

  Definition B := Build_ZeroGpd Bool graph_bits cat_bits gpd_bits.
  Definition K : B $-> B
    := Build_Fun01' (idmap : Bool -> Bool)
         (fun x y b => if x then (if y then b else negb b) else b).
  Definition const (b : Bool) : Unit_0gpd $-> B
    := Build_Fun01' (fun _ : Unit_0gpd => b) (fun _ _ _ => false).
  Definition F := const false.
  Definition G := const true.
  Definition alpha : F $== G := fun _ => false.

  Example fixedF : K $o F = F := idpath.
  Example fixedG : K $o G = G := idpath.
  Example fixed_alpha : K $@L alpha = alpha := idpath.

  (** The actions on objects and graph maps are fixed. The contradiction holds for every [Is1Functor] structure above them, even if one asks for a path rather than conversion. It says nothing about changing the maps allowed or enriching the input as in [paired]. *)
  Example no_post (i : Is1Functor D)
    : fmap2 D (is1functor_F:=i) (K $@L alpha)
      <> fmap D K $@L fmap2 D (is1functor_F:=i) alpha.
  Proof.
    intro h.
    exact (not_fixed_negb _
             (ap (fun p : fmap D F $== fmap D G => snd (p (rev tt))) h^)).
  Defined.

  (** ** The choice of bi-inverse witnesses matters *)

  (** Here composition returns the later arrow. The final identity comparison inserted by [emap] overwrites the [true] retraction witness with [false]. Thus [emap_move] fails even as a path, unlike the computation with [direct]. *)
  Definition e : B $<~> B
    := cate_adjointify (Id B) (Id B) (fun _ => true) (fun _ => true).
  Definition p : false $== equiv_fun_0gpd e^-1$ false := false.

  Example changed_result
    : fmap out (moveR_equiv_M_0gpd (emap D e) (x:=rev false) (y:=rev false)
                  (fmap rev p))
      <> moveR_equiv_M_0gpd e (x:=false) (y:=false) p
    := fun h => true_ne_false h^.
End BooleanArrows.
