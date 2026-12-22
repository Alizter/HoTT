From HoTT Require Import Basics.
From HoTT.WildCat Require Import Core Equiv Displayed DisplayedEquiv.
From HoTT_Contrib.WildCat.SymmetricEquivalences Require Import Reversible.

(** * Displayed and total equivalences *)

(** A variant of [hasequivs_total] for any [DHasEquivs]. Keep its types and constructors, but pair the raw inverse and section/retraction fields instead of using the rebuilt inverse equivalences and their derived comparison cells. This is an explicit choice, not a replacement instance. *)
Definition raw_total {A} (D : A -> Type) `{DHasEquivs A D}
  : HasEquivs (sig D).
Proof.
  snapply Build_HasEquivs.
  1:{ intros [a a'] [b b']. exact {f : a $<~> b & DCatEquiv f a' b'}. }
  all: intros aa' bb' [f f'].
  - exact {fe : CatIsEquiv f & DCatIsEquiv f'}.
  - exists f. exact f'.
  - exact (cate_isequiv f; dcate_isequiv f').
  - intros [fe fe'].
    exact (Build_CatEquiv f (fe:=fe); Build_DCatEquiv f' (fe':=fe')).
  - intros ?; exists (cate_buildequiv_fun f).
    exact (dcate_buildequiv_fun f').
  - exists (cate_inv' _ _ f). exact (dcate_inv' f').
  - exact (cate_issect' _ _ f; dcate_issect' f').
  - exact (cate_isretr' _ _ f; dcate_isretr' f').
  - intros [g g'] [r r'] [s s'].
    exact (catie_adjointify f g r s; dcatie_adjointify f' g' r' s').
Defined.

Section Display.
  Context {A} `{Is1Cat A} {D : A -> Type}
    `{!IsDGraph D, !IsD2Graph D, !IsD01Cat D, !IsD1Cat D}.
  Local Instance HQ : HasEquivs A := q_has A.

  (** Over a quasi-inverse pair, store a displayed inverse and two displayed 2-cells over the actual base witnesses. Inversion swaps the maps and cells in both layers. *)
  Definition dq {a b : A} (e : a $<~> b) {u : D a} {v : D b}
    (f : DHom (cate_fun e) u v) :=
    {g : DHom (cate_fun e^-1$) v u &
      DHom (cate_isretr' a b e) (f $o' g) (DId v) *
      DHom (cate_issect' a b e) (g $o' f) (DId u)}.

  Local Instance DHQ : DHasEquivs D.
  Proof.
    snapply Build_DHasEquivs; intros a b.
    - exact (fun e u v => {f : DHom (cate_fun e) u v & dq e f}).
    - exact (fun f w u v z => dq (Build_CatEquiv f (fe:=w)) z).
    - exact (fun e u v z => z.1).
    - exact (fun e u v z => z.2).
    - exact (fun f w u v z zw => (z; zw)).
    - intros f w u v z zw. exact (DId (D:=fun h : a $-> b => DHom h u v) z).
    - exact (fun e u v z => z.2.1).
    - exact (fun e u v z => snd z.2.2).
    - exact (fun e u v z => fst z.2.2).
    - exact (fun f g r s u v z t p q => (t; (p, q))).
  Defined.

  (** The displayed identity compares the maps over the identity 2-cell, not judgmentally over the library's [cate_inv_V e]. *)
  Context {a b : A} (e : a $<~> b) {u : D a} {v : D b} (w : DCatEquiv e u v).
  Definition displayed_strict : (w^-1$')^-1$' = w := idpath.
  Definition fibre_identity : DGpdHom (Id (cate_fun e))
    (dcate_fun (w^-1$')^-1$') (dcate_fun w)
    := DId (D:=fun h : a $-> b => DHom h u v) (dcate_fun w).
  Fail Definition fibre_old : DGpdHom (cate_inv_V e)
    (dcate_fun (w^-1$')^-1$') (dcate_fun w)
    := DId (D:=fun h : a $-> b => DHom h u v) (dcate_fun w).

  (** With [hasequivs_total] only the underlying map passes this double-inversion test. *)
  Definition both : (a; u) $<~> (b; v) := (e; w).
  Definition both_maps : cate_fun (both^-1$)^-1$ = cate_fun both := idpath.
  Fail Definition both_full : (both^-1$)^-1$ = both := idpath.

  (** With these particular base and displayed structures, [raw_total] computes componentwise, so the entire total equivalence is recovered. *)
  Definition component_flip {s t : sig D} (z : s $<~> t) : t $<~> s
    := (z.1^-1$; z.2^-1$').
  Definition component_strict {s t : sig D} (z : s $<~> t)
    : component_flip (component_flip z) = z := idpath.
  Definition raw_flip {s t : sig D} (z : s $<~> t) : t $<~> s :=
    @cate_inv (sig D) _ _ _ _ (raw_total D) s t z.
  Definition raw_strict {s t : sig D} (z : s $<~> t)
    : raw_flip (raw_flip z) = z := idpath.
  Definition raw_component {s t : sig D} (z : s $<~> t)
    : raw_flip z = component_flip z := idpath.
End Display.
