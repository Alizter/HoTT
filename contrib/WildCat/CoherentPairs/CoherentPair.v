From HoTT Require Import Basics Types.Paths Types.Sigma Types.Equiv.
From HoTT Require Import HFiber Universes.HSet.
From HoTT.WildCat Require Import Core Equiv Universe Paths.

(** * Making reversal compute by storing both directions *)

(** We want to recover the original hom by first projection, but also to reverse a morphism twice by computation. The three representations below differ in what happens to the witnesses when we interchange the two arrows. The [Fail] checks test conversion with [idpath], not the nonexistence of paths. See [PairCounter] for actual obstructions and [PairedClient] for a wild 1-groupoid built from the third representation. *)

Section Reversal.
  Context {A : Type} `{Is0Gpd A}.

  (** ** The graph of reversal *)

  (** Over [f] we just choose an endpoint and a path to it from [f^$]. This is contractible without any assumption on the homs, or even an involution law. *)
  Definition RevGraph (a b : A)
    := {f : a $-> b & {g : b $-> a & f^$ = g}}.

  Definition isequiv_pr1_rev_graph (a b : A)
    : IsEquiv (fun x : RevGraph a b => x.1)
    := isequiv_pr1_contr.

  (** [Is0Gpd] supplies reversal but not this law. With it, an equation in one direction has a mate in the other. *)
  Context (eta : forall {a b : A} (f : a $-> b), (f^$)^$ = f).

  Definition mate {a b : A} {f : a $-> b} {g : b $-> a} (r : f^$ = g)
    : g^$ = f
    := (ap gpd_rev r)^ @ @eta _ _ f.

  Definition swap_graph {a b : A} (x : RevGraph a b) : RevGraph b a
    := (x.2.1; x.1; mate x.2.2).

  (** The arrows return unchanged, but the witness becomes [mate (mate r)]. Contractibility gives a path of triples, not a computation rule for the witness. *)
  Fail Definition swap_graph_twice_strict {a b : A} (x : RevGraph a b)
    : swap_graph (swap_graph x) = x := idpath.

  Definition swap_graph_twice {a b : A} (x : RevGraph a b)
    : swap_graph (swap_graph x) = x
    := path_sigma_hprop (swap_graph (swap_graph x)) x 1.

  (** ** Storing both equations *)

  (** Now swapping only permutes fields. Neither [swap] nor its involution law uses [eta]. *)
  Definition PairData {a b : A} (f : a $-> b)
    := {g : b $-> a & (f^$ = g) * (g^$ = f)}.

  Definition Pair (a b : A) := {f : a $-> b & PairData f}.

  Definition swap {a b : A} (x : Pair a b) : Pair b a
    := (x.2.1; x.1; (snd x.2.2, fst x.2.2)).

  Definition swap_twice {a b : A} (x : Pair a b)
    : swap (swap x) = x := idpath.

  Definition embed {a b : A} (f : a $-> b) : Pair a b
    := (f; f^$; (1, @eta _ _ f)).

  (** Eliminating [g] and the first equation leaves a choice of double-reversal path. An inhabitant of that type need not be unique. *)
  Definition equiv_pair_data {a b : A} (f : a $-> b)
    : PairData f <~> ((f^$)^$ = f).
  Proof.
    refine (equiv_adjointify (fun d => ap gpd_rev (fst d.2) @ snd d.2)
              (fun s => (f^$; (1, s))) _ _).
    - intro s; apply concat_1p.
    - intros [g [r s]]; destruct r; cbn.
      exact (ap (fun t => (f^$; (1, t))) (concat_1p s)).
  Defined.

  (** If projection is an equivalence, its fiber over [f] is contractible. Concatenating with the inverse of its residual path identifies the residual path space with the loop space at [f]. Thus every loop is trivial. This direction does not assume [eta]. *)
  Definition hset_isequiv_pr1_pair (a b : A)
    (e : IsEquiv (@pr1 _ (@PairData a b)))
    : IsHSet (a $-> b).
  Proof.
    apply @hset_axiomK; intros f l.
    pose (fiber := contr_map_isequiv (@pr1 _ (@PairData a b)) f).
    pose (data := contr_equiv' _ (hfiber_fibration f (@PairData a b))^-1).
    pose (residual := contr_equiv' _ (equiv_pair_data f)).
    pose (loops := contr_equiv' _
                     (equiv_concat_l (center ((f^$)^$ = f))^ f)).
    exact (path_contr l 1).
  Defined.

  (** Conversely, for a set-valued hom, [eta] inhabits a proposition. *)
  Definition isequiv_pr1_pair (a b : A) `{!IsHSet (a $-> b)}
    : IsEquiv (@pr1 _ (@PairData a b)).
  Proof.
    apply @isequiv_pr1_contr; intro f.
    pose (residual := contr_inhabited_hprop _ (@eta _ _ f)).
    exact (contr_equiv' _ (equiv_pair_data f)^-1).
  Defined.

  (** ** A further layer of coherence *)

  (** Constrain each equation to be the mate of the other. Keeping both comparisons lets us permute the witnesses again, instead of recomputing either comparison. *)
  Definition CoherentData {a b : A} (f : a $-> b)
    := {g : b $-> a & {r : f^$ = g & {s : g^$ = f &
          (mate r = s) * (mate s = r)}}}.

  Definition CoherentPair (a b : A) := {f : a $-> b & CoherentData f}.

  Definition turn {a b : A} (x : CoherentPair a b) : CoherentPair b a
    := (x.2.1; x.1; x.2.2.2.1; x.2.2.1;
          (snd x.2.2.2.2, fst x.2.2.2.2)).

  Definition turn_twice {a b : A} (x : CoherentPair a b)
    : turn (turn x) = x := idpath.

  (** Eliminating [r] and the comparison [mate r = s] leaves [mate (mate r) = r] at [r := 1]. We ask for a coherent [eta] to supply this witness. Now it suffices that the reverse hom be a 1-type: the remaining equality between paths is then a proposition. *)
  Context (coh : forall {a b : A} {f : a $-> b} {g : b $-> a}
                   (r : f^$ = g), mate (mate r) = r).

  Definition isequiv_pr1_coherent (a b : A) `{!IsTrunc 1 (b $-> a)}
    : IsEquiv (@pr1 _ (@CoherentData a b)).
  Proof.
    apply @isequiv_pr1_contr; intro f.
    refine (Build_Contr _ (f^$; 1; mate (f:=f) 1; (1, @coh _ _ f _ 1)) _).
    intros [g [r [s [t u]]]]; destruct r, t.
    exact (ap (fun v => (f^$; 1; mate (f:=f) 1; (1, v)))
             (path_ishprop _ u)).
  Defined.
End Reversal.

(** ** Composition for the two-equation representation *)

Section Wild.
  Context {A : Type} `{Is1Gpd A, !HasMorExt A}.

  (** Morphism extensionality turns the wild groupoid laws into paths. Compose the backward arrows in the opposite order, and use the same recipe for both reversal equations. *)
  Definition pair_comp {a b c : A} (y : Pair b c) (x : Pair a b)
    : Pair a c
    := (y.1 $o x.1; x.2.1 $o y.2.1;
          (gpd_strong_rev_pp _ _ @ ap011 cat_comp (fst x.2.2) (fst y.2.2),
           gpd_strong_rev_pp _ _ @ ap011 cat_comp (snd y.2.2) (snd x.2.2))).

  Definition swap_comp {a b c : A} (y : Pair b c) (x : Pair a b)
    : swap (pair_comp y x) = pair_comp (swap x) (swap y) := idpath.

  Definition pair_id (a : A) : Pair a a
    := (Id a; Id a; (gpd_strong_rev_1, gpd_strong_rev_1)).

  Definition swap_id (a : A) : swap (pair_id a) = pair_id a := idpath.

  (** This symmetry does not make the unit law compute, nor does embedding a reversed arrow compute to swapping the embedded arrow. In the latter case even the backward arrows are [f] and [(f^$)^$]. *)
  Fail Definition pair_comp_id {a b : A} (x : Pair a b)
    : pair_comp (pair_id b) x = x := idpath.

  Let lift {a b : A} (f : a $-> b) : Pair a b
    := embed (fun _ _ g => gpd_strong_rev_rev g) f.

  Fail Definition swap_lift {a b : A} (f : a $-> b)
    : swap (lift f) = lift (f^$) := idpath.
End Wild.

(** In the core of types the arrows are equivalences. Function extensionality and sethood of the target suffice for this hom to be a set. *)
Definition equiv_pair_equiv `{Funext} (X Y : Type) `{!IsHSet Y}
  : Pair (Build_core X) (Build_core Y) <~> (X <~> Y).
Proof.
  srapply Build_Equiv.
  - exact pr1.
  - rapply (isequiv_pr1_pair (fun _ _ g => gpd_strong_rev_rev g)
              (Build_core X) (Build_core Y)).
Defined.

(** For paths, [inv_V] is coherent by path induction. In a 2-type the path spaces are 1-types, so the extra comparisons suffice. *)
Section Paths.
  Context {A : Type} `{!IsTrunc 2 A}.

  Definition paired_paths (a b : A)
    : @CoherentPair A (isgraph_paths A) (is01cat_paths A)
        (is0gpd_paths A) (@inv_V A) a b <~> (a = b).
  Proof.
    srapply Build_Equiv.
    - exact pr1.
    - napply (@isequiv_pr1_coherent A (isgraph_paths A) (is01cat_paths A)
                (is0gpd_paths A) (@inv_V A) _ a b).
      + intros x y f g r; destruct r, f; reflexivity.
      + exact _.
  Defined.
End Paths.
