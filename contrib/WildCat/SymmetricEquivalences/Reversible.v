From HoTT Require Import Basics.
From HoTT.WildCat Require Import Core Opposite Equiv Square Displayed DisplayedEquiv.

(** * Inversion by swapping the data *)

(** [HasEquivs] lets us choose the type of equivalences and how to build them from a quasi-inverse. The library's [cat_hasequivs] stores separate right and left inverses. Instead, [q_has] stores one inverse and two 2-cells, with no coherence condition. Now [cate_inv] just exchanges the maps and the two cells. We use this choice locally: [Defect] measures the extra data it retains. *)
Definition q_has A `{Is1Cat A} : HasEquivs A.
Proof.
  srapply Build_HasEquivs; intros x y.
  - exact {f : x $-> y & {g : y $-> x &
      (f $o g $== Id y) * (g $o f $== Id x)}}.
  - intro f. exact {g : y $-> x &
      (f $o g $== Id y) * (g $o f $== Id x)}.
  - exact (fun e => e.1).
  - exact (fun e => e.2).
  - exact (fun f w => (f; w)).
  - intros f w. exact (Id f).
  - exact (fun e => e.2.1).
  - exact (fun e => snd e.2.2).
  - exact (fun e => fst e.2.2).
  - exact (fun f g r s => (g; (r, s))).
Defined.

(** Throughout these experiments [idpath] tests judgmental equality. [Fail] records that a proposed term does not typecheck, not that the type is empty. For actual counterexamples to two round trips, see [Twin.Indiscrete]. *)
Section Client.
  Context {A} `{Is1Cat A}.
  Local Instance here : HasEquivs A := q_has A.
  Context {a b c d : A} (e : a $<~> b) (f : b $<~> c) (g : c $<~> d).

  Definition q_twice : (e^-1$)^-1$ = e := idpath.
  Definition q_inv_sect
    : cate_issect' _ _ e^-1$ = cate_isretr' _ _ e := idpath.
  Definition q_inv_comp
    : cate_fun (f $oE e)^-1$ = cate_fun (e^-1$ $oE f^-1$) := idpath.
  Definition q_inv_id : cate_fun (id_cate a)^-1$ = Id a := idpath.
  Definition q_build : Build_CatEquiv (cate_fun e) = e := idpath.
  Definition q_core (x y : core A) (h : x $-> y) : (h^$)^$ = h := idpath.

  (** The inherited [hasequivs_op] reuses the same records. Choosing [q_has] afresh on the opposite orders the two cells differently. *)
  Definition q_dual : @cate_inv A^op _ _ _ _ _ b a e = e^-1$ := idpath.
  Definition q_dual_comp
    : @compose_cate A^op _ _ _ _ _ c b a e f = f $oE e := idpath.
  Fail Definition q_dual_rechosen
    : @CatEquiv A^op _ _ _ _ (q_has A^op) b a = (a $<~> b) := idpath.

  (** The derived comparison cells include whiskering and composition, even when the raw fields compute. Nor do the usual identity and composite witnesses have the required symmetry. *)
  Fail Definition q_twice_proof : cate_inv_V e = Id (cate_fun e) := idpath.
  Fail Definition q_sect : cate_issect e^-1$ = cate_isretr e := idpath.
  Fail Definition q_comp : (f $oE e)^-1$ = e^-1$ $oE f^-1$ := idpath.
  Fail Definition q_ident : (id_cate a)^-1$ = id_cate a := idpath.
  Fail Definition q_unit : e $oE id_cate a = e := idpath.
  Fail Definition q_assoc : (g $oE f) $oE e = g $oE (f $oE e) := idpath.

  (** Choose the same unitor twice and compute the section as the retraction for the reversed pair. This favors inversion over passage to the opposite; see [Duality] below. *)
  Definition pure_id (x : A) := cate_adjointify (Id x) (Id x)
    (cat_idl (Id x)) (cat_idl (Id x)).
  Definition pure_comp {x y z : A} (h : y $<~> z) (k : x $<~> y) :=
    cate_adjointify (h $o k) (k^-1$ $o h^-1$)
      (compose_catie_isretr h k) (compose_catie_isretr k^-1$ h^-1$).
  Definition pure_ident : (pure_id a)^-1$ = pure_id a := idpath.
  Definition pure_reverse
    : (pure_comp f e)^-1$ = pure_comp e^-1$ f^-1$ := idpath.
  Fail Definition pure_old : pure_comp f e = f $oE e := idpath.

  (** The boundaries now agree without pasting in comparison cells. The interiors need not compute to the same cell. *)
  Context (k : c $<~> d) (l : a $-> c) (r : b $-> d) (s : Square l r e k).
  Definition restore : Square l r e k
    := hinverse e^-1$ k^-1$ (hinverse e k s).
  Fail Definition restore_cell : restore = s := idpath.
  Definition corner {x : A} (h : c $<~> x)
    : Square (h $o l) r e (k $o h^-1$) := whiskerBL (f:=h^-1$) s.
  Fail Definition corner_cell {x : A} (h : c $<~> x)
    : corner h = whiskerLB (f:=h) s := idpath.

  (** Likewise the displayed double inverse lies over [e], but for arbitrary displayed equivalences we still use [dcate_inv_V] to compare the maps. *)
  Context {D : A -> Type} `{!IsDGraph D, !IsD2Graph D, !IsD01Cat D,
    !IsD1Cat D, !DHasEquivs D} {u : D a} {v : D b} (w : DCatEquiv e u v).
  Definition displayed_restore : DCatEquiv e u v := (w^-1$')^-1$'.
  Fail Definition displayed_cell : displayed_restore = w := idpath.
  Definition displayed_comparison
    : DGpdHom (cate_inv_V e) (dcate_fun displayed_restore) (dcate_fun w)
    := dcate_inv_V w.
End Client.

(** With abstract [HasEquivs] even the boundaries require correction. The second witness for [pure_comp] also has the wrong endpoints here. *)
Section Ordinary.
  Context {A} `{HasEquivs A} {a b c d : A}
    (e : a $<~> b) (k : c $<~> d) (l : a $-> c) (r : b $-> d)
    (s : Square l r e k).
  Fail Definition restore_direct : Square l r e k
    := hinverse e^-1$ k^-1$ (hinverse e k s).
  Definition restore_old : Square l r e k :=
    vconcatR (vconcatL (cate_inv_V e)^$ (hinverse e^-1$ k^-1$ (hinverse e k s)))
      (cate_inv_V k)^$.
  Definition alt_id (x : A) := cate_adjointify (Id x) (Id x)
    (cat_idl (Id x)) (cat_idl (Id x)).
  Fail Definition alt_comp {x y z : A} (h : y $<~> z) (m : x $<~> y) :=
    cate_adjointify (h $o m) (m^-1$ $o h^-1$)
      (compose_catie_isretr h m) (compose_catie_isretr m^-1$ h^-1$).
End Ordinary.

(** Apply the alternative recipes in the opposite with the inherited equivalences. The underlying composite agrees but the choices of witnesses no longer match. *)
Section Duality.
  Context {A} `{Is1Cat A}.
  Local Instance there : HasEquivs A := q_has A.
  Context {a b c : A} (e : a $<~> b) (f : b $<~> c).
  Definition alt_op : a $<~> c :=
    @cate_adjointify A^op _ _ _ _ _ c a (f $o e) (e^-1$ $o f^-1$)
      (@compose_catie_isretr A^op _ _ _ _ _ c b a e f)
      (@compose_catie_isretr A^op _ _ _ _ _ a b c f^-1$ e^-1$).
  Definition same_map : cate_fun alt_op = cate_fun (pure_comp f e) := idpath.
  Fail Definition alt_is_dual : alt_op = pure_comp f e := idpath.
  Definition alt_id_op : a $<~> a := @alt_id A^op isgraph_op is2graph_op
    is01cat_op is1cat_op hasequivs_op a.
  Fail Definition id_is_dual : alt_id_op = pure_id a := idpath.
End Duality.
