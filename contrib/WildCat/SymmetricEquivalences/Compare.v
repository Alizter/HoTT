From HoTT Require Import Basics.
From HoTT.WildCat Require Import Core Equiv EquivGpd.
From HoTT_Contrib.WildCat.SymmetricEquivalences Require Import Reversible.

(** * Comparing choices of equivalences *)

(** For any two choices, rebuild each equivalence using the same forward map, inverse and witnesses. The result has a 2-cell to the original map. Since 2-cells in the core only see forward maps, this gives split essential surjectivity and reflection of the existence of 2-cells on each core hom 0-groupoid. This comparison alone does not give an equivalence of the underlying types. *)
Section Compare.
  Context {A} `{Is1Cat A} (U V : HasEquivs A) (a b : A).
  Local Abbreviation CE W x y := (@CatEquiv A _ _ _ _ W x y) (only parsing).

  Definition change_view (e : CE U a b) : CE V a b :=
    @cate_adjointify A _ _ _ _ V a b (cate_fun e) (cate_inv' a b e)
      (cate_isretr' a b e) (cate_issect' a b e).
  Definition change_map (e : CE U a b)
    : cate_fun (change_view e) $== cate_fun e
    := cate_buildequiv_fun' a b _ _.

  (** Specify the two structures on the core explicitly. *)
  Local Abbreviation C W := (@Hom (core A) (@isgraph_core A _ _ _ _ W)
    (Build_core a) (Build_core b)) (only parsing).
  Local Abbreviation G W := (@is2graph_core A _ _ _ _ W
    (Build_core a) (Build_core b)) (only parsing).
  Local Abbreviation I W := (@is01cat_core_hom A _ _ _ _ W
    (Build_core a) (Build_core b)) (only parsing).
  Local Abbreviation R W := (@is0gpd_core_hom A _ _ _ _ W
    (Build_core a) (Build_core b)) (only parsing).

  Definition change_fmap : @Is0Functor (C U) (C V) (G U) (G V) change_view.
  Proof.
    constructor. intros e f p.
    exact (change_map e $@ p $@ (change_map f)^$).
  Defined.

  Definition change_weak : @IsSurjInj (C U) (C V) (G U) (I U) (R U)
    (G V) (I V) (R V) change_view change_fmap.
  Proof.
    constructor.
    - intro f. change (CE V a b) in f.
      pose (e := @cate_adjointify A _ _ _ _ U a b (cate_fun f)
        (cate_inv' a b f) (cate_isretr' a b f) (cate_issect' a b f)).
      exists e. refine (change_map e $@ _). apply cate_buildequiv_fun'.
    - intros e f p. exact ((change_map e)^$ $@ p $@ change_map f).
  Defined.
End Compare.

(** For [cat_hasequivs] and [q_has] both directions preserve the forward map strictly. Going to bi-invertibility duplicates the inverse; going back takes the right inverse and derives its section cell. *)
Section Bi.
  Context {A} `{Is1Cat A} {a b : A}.
  Local Instance hereQ : HasEquivs A := q_has A.

  Definition from_bi (e : Cat_BiInv A a b) : a $<~> b :=
    cate_adjointify e (cat_equiv_inv e) (cat_eisretr e) (cat_eissect e).
  Definition to_bi (e : a $<~> b) : Cat_BiInv A a b :=
    @Build_Cat_BiInv A _ _ _ _ a b (cate_fun e)
      (Build_Cat_IsBiInv (cate_fun e^-1$) (cate_isretr' _ _ e)
        (cate_fun e^-1$) (cate_issect' _ _ e)).
  Definition kept_map (e : Cat_BiInv A a b)
    : cat_equiv_fun _ _ _ (to_bi (from_bi e)) = e :> (a $-> b) := idpath.
  Fail Definition round_bi (e : Cat_BiInv A a b)
    : to_bi (from_bi e) = e := idpath.
  Fail Definition round_q (e : a $<~> b) : from_bi (to_bi e) = e := idpath.

  (** It suffices that 2-cells into the source identity be propositions. [HasMorExt A] turns the comparison between the two inverses into a path; only the section cell then needs to be identified. *)
  Context `{!HasMorExt A} (thin : forall f : a $-> a, IsHProp (f $== Id a)).
  Definition round_bi_thin (e : Cat_BiInv A a b) : to_bi (from_bi e) = e.
  Proof.
    destruct e as [f [g r h s]].
    pose (p := path_hom (cat_inverses_homotopic f
      (bif:=Build_Cat_IsBiInv g r h s))).
    cbn in p. destruct p.
    refine (ap (fun t => @Build_Cat_BiInv A _ _ _ _ a b f
      (Build_Cat_IsBiInv g r g t)) _).
    apply path_ishprop.
  Defined.

  Definition round_q_thin (e : a $<~> b) : from_bi (to_bi e) = e.
  Proof.
    refine (ap (fun s => cate_adjointify (cate_fun e) (cate_fun e^-1$)
      (cate_isretr' _ _ e) s) _).
    apply path_ishprop.
  Defined.

  Definition equiv_bi_q : Cat_BiInv A a b <~> (a $<~> b)
    := equiv_adjointify from_bi to_bi round_q_thin round_bi_thin.
End Bi.
