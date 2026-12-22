From HoTT Require Import Basics Types.Paths Types.Prod Types.Sigma Types.Equiv.
From HoTT.WildCat Require Import Core Equiv Yoneda.
From HoTT_Contrib.WildCat.SymmetricEquivalences Require Import Reversible Compare.

(** * The extra identity 2-loop *)

(** Assume [HasMorExt A]: for all parallel maps [f] and [g], [GpdHom_path : (f = g) -> (f $== g)] is an equivalence. The splitting below needs neither [HasMorExt (core A)] nor the thinness assumption of [equiv_bi_q]. *)
Section Defect.
  Context {A} `{HasMorExt A} {a b : A}.
  Local Instance q_here : HasEquivs A := q_has A.

  (** The two one-sided inverse types make sense even without morphism extensionality. *)
  Definition R (f : a $-> b) := {g : b $-> a & f $o g $== Id b}.
  Definition S (f : a $-> b) := {g : b $-> a & g $o f $== Id a}.

  (** For an equivalence, [R] and [S] are equivalent to fibers over identities of post- and precomposition, respectively. Both composition maps are equivalences of types. Choose the stored right inverse as center so we can use the stored section below. *)
  Definition contr_R (e : a $<~> b) : Contr (R e).
  Proof.
    refine (contr_change_center (cate_fun e^-1$; cate_isretr' _ _ e)).
    pose (k := equiv_postcompose_cat_equiv (x:=b) e).
    refine (contr_equiv' (hfiber k (Id b)) _).
    apply equiv_functor_sigma_id. intro g.
    exact (Build_Equiv _ _ GpdHom_path _).
  Defined.

  Definition contr_S (e : a $<~> b) : Contr (S e).
  Proof.
    pose (k := equiv_precompose_cat_equiv (z:=a) e).
    refine (contr_equiv' (hfiber k (Id a)) _).
    apply equiv_functor_sigma_id. intro g.
    exact (Build_Equiv _ _ GpdHom_path _).
  Defined.

  (** Independent choices give a product of contractible types. *)
  Definition equiv_bi_prod (f : a $-> b) : R f * S f <~> Cat_IsBiInv f.
  Proof.
    unfold R, S. make_equiv.
  Defined.

  Definition contr_bi (e : a $<~> b) : Contr (Cat_IsBiInv (cate_fun e)).
  Proof.
    pose proof (contr_R e). pose proof (contr_S e).
    exact (contr_equiv' _ (equiv_bi_prod (cate_fun e))).
  Defined.

  Definition prop_bi (f : a $-> b) : IsHProp (Cat_IsBiInv f).
  Proof.
    apply hprop_inhabited_contr. intro w.
    exact (contr_bi (from_bi (@Build_Cat_BiInv A _ _ _ _ a b f w))).
  Defined.

  (** Sharing the inverse changes the calculation. After contracting [R f], what remains is a section cell for a fixed inverse, not all of [S f]. *)
  Definition reduce_q (f : a $-> b)
    : CatIsEquiv f <~> {p : R f & p.1 $o f $== Id a}.
  Proof.
    change ({g : b $-> a & (f $o g $== Id b) * (g $o f $== Id a)}
      <~> {p : R f & p.1 $o f $== Id a}).
    unfold R. make_equiv.
  Defined.

  (** Convert the remaining cell to a path and prepend the inverse of the chosen section path. This identifies the choices with 2-loops on the source identity. *)
  Definition defect (e : a $<~> b)
    : CatIsEquiv (cate_fun e) <~> (Id a $== Id a).
  Proof.
    refine (_ oE @equiv_contr_sigma _ _ (contr_R e) oE reduce_q (cate_fun e)).
    refine (Build_Equiv _ _ GpdHom_path _
      oE equiv_concat_l (path_hom (cate_issect' _ _ e))^ _ oE _).
    apply equiv_inverse. exact (Build_Equiv _ _ GpdHom_path _).
  Defined.

  (** Add contractible bi-invertibility data, then regroup by the bi-invertible map. This provides a reference quasi-inverse for each fiber of the projection. *)
  Definition reorder
    : {e : a $<~> b & Cat_IsBiInv (cate_fun e)}
      <~> {e : Cat_BiInv A a b & CatIsEquiv (cat_equiv_fun _ _ _ e)}.
  Proof.
    change ({e : {f : a $-> b & CatIsEquiv f} & Cat_IsBiInv e.1}
      <~> {e : Cat_BiInv A a b & CatIsEquiv (cat_equiv_fun _ _ _ e)}).
    make_equiv.
  Defined.

  Definition full_defect
    : (a $<~> b) <~> Cat_BiInv A a b * (Id a $== Id a).
  Proof.
    refine (equiv_sigma_prod0 _ _ oE _ oE reorder oE
      (@equiv_sigma_contr _ _ contr_bi)^-1).
    apply equiv_functor_sigma_id. intro e. exact (defect (from_bi e)).
  Defined.

  Definition projection (e : a $<~> b) : fst (full_defect e) = to_bi e.
  Proof.
    exact (ap (fun w => @Build_Cat_BiInv A _ _ _ _ a b (cate_fun e) w)
      (@path_ishprop _ (prop_bi (cate_fun e)) _ _)).
  Defined.
End Defect.

(** ** Necessary conditions for this choice of equivalences *)

(** Still assuming [HasMorExt A], we can give the identity map any loop label. Either categorical univalence for [q_has] or morphism extensionality for its core forces all these labels to agree. These are necessary conditions, not converses or obstructions to other [HasEquivs] choices. *)
Section Consequences.
  Context {A} `{HasMorExt A} (a : A).
  Local Instance here : HasEquivs A := q_has A.

  Definition label {b : A} (e : a $<~> b) : Id a $== Id a
    := snd (full_defect e).
  Definition center_label := label (id_cate a).
  Definition with_label (p : Id a $== Id a) : a $<~> a
    := full_defect^-1 (to_bi (id_cate a), p).
  Definition all_labels (p : Id a $== Id a) : label (with_label p) = p
    := ap snd (eisretr full_defect (to_bi (id_cate a), p)).

  (** By univalence it suffices to consider equivalences arising from paths; path induction reduces these to the identity. *)
  Definition label_univalent `{!IsUnivalent1Cat A} {b : A} (e : a $<~> b)
    : center_label = label e.
  Proof.
    refine (_ @ ap label (eisretr (cat_equiv_path a b) e)).
    generalize ((cat_equiv_path a b)^-1 e). clear e. intros []. exact idpath.
  Defined.

  Definition univalent_requires `{!IsUnivalent1Cat A} : Contr (Id a $== Id a)
    := Build_Contr _ center_label
         (fun p => label_univalent (with_label p) @ all_labels p).

  (** Core 2-cells see only the forward map. Thus the same identity 2-cell compares the identity equivalence with every relabeling. *)
  Definition core_ext_requires `{!HasMorExt (core A)} : Contr (Id a $== Id a).
  Proof.
    refine (Build_Contr _ center_label (fun p => _ @ all_labels p)).
    refine (ap label _).
    refine (@path_hom (core A) _ _ _ _ _ (Build_core a) (Build_core a)
      (id_cate a) (with_label p) _).
    exact (Id (Id a)).
  Defined.
End Consequences.
