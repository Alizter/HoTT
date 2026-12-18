From HoTT Require Import Basics Types.Bool Types.Prod Types.Sigma.
From HoTT.WildCat Require Import Core Equiv.
From HoTT_Contrib.WildCat.SymmetricEquivalences Require Import Reversible Compare Defect.

(** * Two linked bi-invertible maps *)

(** Can we keep the independent left inverses of bi-invertibility and still reverse strictly? Start with a quasi-inverse pair. Each map is the designated right inverse of the other; give each its own left inverse and section cell. *)
Section Twins.
  Context {A} `{Is1Cat A}.
  Local Instance HQ : HasEquivs A := q_has A.
  Definition Twin {a b : A} (e : a $<~> b) := S e * S e^-1$.

  Definition twin_has : HasEquivs A.
  Proof.
    srapply Build_HasEquivs; intros a b.
    - exact {e : a $<~> b & Twin e}.
    - intro f. exact {w : CatIsEquiv f & Twin (Build_CatEquiv f (fe:=w))}.
    - exact (fun e => cate_fun e.1).
    - exact (fun e => (cate_isequiv e.1; e.2)).
    - exact (fun f w => (Build_CatEquiv f (fe:=w.1); w.2)).
    - intros f w. exact (Id f).
    - exact (fun e => cate_fun e.1^-1$).
    - exact (fun e => cate_issect' a b e.1).
    - exact (fun e => cate_isretr' a b e.1).
    - exact (fun f g r s => (catie_adjointify f g r s; ((g; s), (f; r)))).
  Defined.

  Local Abbreviation T a b := (@CatEquiv A _ _ _ _ twin_has a b) (only parsing).

  (** [swap] exchanges all the data. In contrast, [cate_inv] calls adjointification, which receives only the quasi-inverse data and rebuilds the extra left inverses from it. *)
  Definition swap {a b : A} (e : T a b) : T b a
    := (e.1^-1$; (snd e.2, fst e.2)).
  Definition flip {a b : A} (e : T a b) : T b a := e^-1$.
  Definition left {a b : A} (e : T a b) : Cat_BiInv A a b :=
    @Build_Cat_BiInv A _ _ _ _ a b (cate_fun e.1)
      (Build_Cat_IsBiInv (cate_fun e.1^-1$) (cate_isretr' _ _ e.1)
        (fst e.2).1 (fst e.2).2).
  Definition right {a b : A} (e : T a b) : Cat_BiInv A b a := left (swap e).

  Definition twin_swap {a b : A} (e : T a b) : swap (swap e) = e := idpath.
  Definition twin_map {a b : A} (e : T a b) : (flip (flip e)).1 = e.1 := idpath.
  Fail Definition twin_twice {a b : A} (e : T a b) : flip (flip e) = e := idpath.
  Fail Definition twin_inv {a b : A} (e : T a b) : flip e = swap e := idpath.

  (** Under [HasMorExt A] the two extra choices are contractible. Thus the twin type retains precisely the same loop factor as [q_has], not just bi-invertibility. *)
  Definition twin_equiv `{!HasMorExt A} (a b : A) : T a b <~> (a $<~> b).
  Proof.
    snapply equiv_sigma_contr. intro e. unfold Twin.
    pose proof (contr_S e). pose proof (contr_S e^-1$). exact _.
  Defined.
End Twins.

(** ** Actual failures of round trips without morphism extensionality *)

(** There is one object, two arrows and exactly one 2-cell between any two arrows. Identities and composites are [false]. Here [HasMorExt] would turn a 2-cell into a path from [false] to [true]. *)
Module Indiscrete.
  Local Instance graph : IsGraph Unit := Build_IsGraph _ (fun _ _ => Bool).
  Local Instance cat : Is01Cat Unit :=
    Build_Is01Cat _ _ (fun _ => false) (fun _ _ _ _ _ => false).
  Local Instance graph2 : Is2Graph Unit
    := fun _ _ => Build_IsGraph _ (fun _ _ => Unit).
  Local Instance one : Is1Cat Unit.
  Proof.
    snapply Build_Is1Cat.
    - intros a b. snapply Build_Is01Cat; intros; exact tt.
    - intros a b. snapply Build_Is0Gpd. intros; exact tt.
    - intros a b c g. snapply Build_Is0Functor. intros; exact tt.
    - intros a b c f. snapply Build_Is0Functor. intros; exact tt.
    - intros; exact tt.
    - intros; exact tt.
    - intros; exact tt.
    - intros; exact tt.
  Defined.

  (** Both round trips replace the chosen left inverse [true] by [false]. Reading that field back disproves the proposed paths, rather than just ruling out [idpath]. *)
  Definition e : @CatEquiv Unit _ _ _ _ twin_has tt tt :=
    ((false; (false; (tt, tt))); ((true; tt), (true; tt))).
  Definition readback (k : Cat_BiInv Unit tt tt) : Bool := cat_equiv_inv' k.
  Definition no_twin_round : ~ (flip (flip e) = e)
    := fun p => false_ne_true (ap (fun k => readback (left k)) p).
  Definition no_bi_round : ~ (to_bi (from_bi (left e)) = left e)
    := fun p => false_ne_true (ap readback p).
End Indiscrete.
