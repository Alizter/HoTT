Require Import HoTT.Basics HoTT.Types.Sigma.
From HoTT.WildCat Require Import Core Equiv EquivGpd Opposite NatTrans
  FunctorCat Graph ZeroGroupoid.

(** * Reversible completion of wild 0-groupoids *)

(** [Is0Gpd] supplies a reversal, not laws for it. Store an independent arrow in each direction so that reversal becomes a strict involution. This does not make the arrows mutually inverse, and it changes the hom types. *)

(** Throughout, [Fail Example ... := idpath] tests only failure of conversion. [Obstructions] gives actual inequalities and a no-go result for postwhiskering. *)

Record Rev (A : Type) := rev { out : A }.
Arguments rev {A} _.
Arguments out {A} _.

Instance graph_rev {A} `{IsGraph A} : IsGraph (Rev A)
  := {| Hom x y := (out x $-> out y) * (out y $-> out x) |}.

Instance cat_rev {A} `{Is01Cat A} : Is01Cat (Rev A).
Proof.
  srapply Build_Is01Cat.
  - intro x; exact (Id (out x), Id (out x)).
  - intros x y z q p; exact (fst q $o fst p, snd p $o snd q).
Defined.

Instance gpd_rev_pair {A} `{Is01Cat A} : Is0Gpd (Rev A).
Proof.
  constructor; intros x y p; exact (snd p, fst p).
Defined.

Instance functor_out {A} `{IsGraph A} : Is0Functor (@out A).
Proof.
  constructor; intros x y p; exact (fst p).
Defined.

Section Reversal.
  Context {A} `{Is01Cat A} {a b c : Rev A} (p : a $== b) (q : b $== c).

  Example rev_rev : (p^$)^$ = p := idpath.
  Example rev_comp : (p $@ q)^$ = q^$ $@ p^$ := idpath.
  Example rev_id : (Id a)^$ = Id a := idpath.
  Example out_comp : fmap out (p $@ q) = fmap out q $o fmap out p := idpath.
  Example out_id : fmap out (Id a) = Id (out a) := idpath.
End Reversal.

(** The library's opposite functor now gives a strict self-duality. *)
Definition dual (A : Type) `{Is0Gpd A} : Fun01 A^op A
  := Build_Fun01 (A:=A^op) (B:=A) (fun a => a)
       (fun01_is0functor:=op0gpd_fun A).

Fail Example dual_square_old {A} `{Is0Gpd A}
  : fun01_compose (dual A) (fun01_op _ _ (dual A)) = fun01_id := idpath.
Example dual_square {A} `{Is01Cat A}
  : fun01_compose (dual (Rev A)) (fun01_op _ _ (dual (Rev A))) = fun01_id
  := idpath.

(** ** Lifting graph maps *)

(** No reversal on [B] is needed. If reversal on [A] is involutive, the lift preserves it. Conversely, a reversal-preserving map into [Rev B] is recovered pointwise from its projection. This is not a uniqueness claim about bundled maps with proofs of laws. *)
Section Lift.
  Context {A B : Type} `{Is0Gpd A, IsGraph B}.

  Definition coextend (F : Fun01 A B) : Fun01 A (Rev B)
    := Build_Fun01' (rev o F) (fun x y p => (fmap F p, fmap F (p^$))).

  Example coextend_out (F : Fun01 A B)
    : fun01_compose (Build_Fun01 out) (coextend F) = F := idpath.

  Definition coextend_rev (F : Fun01 A B) `{!Is01Cat B} {x y : A}
    (p : x $== y) (h : (p^$)^$ = p)
    : fmap (coextend F) (p^$) = (fmap (coextend F) p)^$
    := ap (fun q => (fmap F (p^$), fmap F q)) h.

  Definition coextend_unique (G : Fun01 A (Rev B)) `{!Is01Cat B}
    {x y : A} (p : x $== y) (h : fmap G (p^$) = (fmap G p)^$)
    : fmap (coextend (fun01_compose (Build_Fun01 out) G)) p = fmap G p
    := ap (fun q => (fst (fmap G p), fst q)) h.
End Lift.

(** ** What does projection preserve? *)

(** If [A] already has reversal we can supply a missing return arrow. [IsSurjInj] asks for a chosen preimage up to [$==] of each object and a way to turn any arrow between images into an arrow between sources. It does not require an equivalence of hom types. *)
Instance functor_rev {A} `{Is0Gpd A} : Is0Functor (@rev A).
Proof.
  constructor; intros x y p; exact (p, p^$).
Defined.

Instance surjinj_out {A} `{Is0Gpd A} : IsSurjInj (@out A).
Proof.
  constructor.
  - intro x; exact (rev x; Id x).
  - intros x y p; exact (p, p^$).
Defined.

(** Requiring the return arrow to be the given reversal would recover the original hom type. But closure under swapping then requires exactly the involutivity we set out to obtain. *)
Section Coherent.
  Context {A} `{Is0Gpd A}.

  Definition Coherent (a b : A) := {f : a $== b & {g : b $== a & f^$ = g}}.

  Example same_hom (a b : A) : Coherent a b <~> (a $== b)
    := equiv_sigma_contr (fun f : a $== b => {g : b $== a & f^$ = g}).

  Example swap_iff (a b : A)
    : (forall p : Coherent a b, (p.2.1)^$ = p.1)
      <-> (forall f : a $== b, (f^$)^$ = f).
  Proof.
    split.
    - intros s f; exact (s (f; (f^$; idpath))).
    - intros h [f [g p]]; destruct p; exact (h f).
  Defined.
End Coherent.

(** ** An endofunctor of [ZeroGpd] *)

(** On a graph map [F], apply [F] to both arrows. On a single transformation, use the target reversal to fill in the second component. [Is1Functor] imposes no laws on this action on transformations. *)
Definition D (A : ZeroGpd) : ZeroGpd := Build_ZeroGpd (Rev A) _ _ _.

Definition proj (A : ZeroGpd) : D A $-> A := Build_Fun01 out.
Definition incl (A : ZeroGpd) : A $-> D A := Build_Fun01 rev.

Instance functor_D : Is0Functor D.
Proof.
  constructor; intros A B F.
  exact (coextend (F $o proj A)).
Defined.

Instance functor1_D : Is1Functor D.
Proof.
  constructor.
  - intros A B F G alpha a; exact (alpha (out a), (alpha (out a))^$).
  - intros A; reflexivity.
  - intros A B C F G; reflexivity.
Defined.

(** Equivalences in [ZeroGpd] are bi-invertible graph maps. Both inverse laws here use only identity arrows at objects: 2-cells are pointwise families, with no naturality requirement. *)
Definition proj_equiv (A : ZeroGpd) : D A $<~> A.
Proof.
  refine (cate_adjointify (proj A) (incl A) _ _); intro a; reflexivity.
Defined.

Definition proj_natural : NatEquiv D idmap.
Proof.
  snapply Build_NatEquiv.
  - exact proj_equiv.
  - snapply Build_Is1Natural'; intros A B F; reflexivity.
Defined.

Definition incl_natural : NatEquiv idmap D := natequiv_inverse proj_natural.

Section Laws.
  Context {A B C : ZeroGpd} (F : A $-> B) (K : B $-> C).
  Let DF : Fun01 (D A) (D B) := fmap D F.

  Example D_id : fmap D (Id A) = Id (D A) := idpath.
  Example D_comp : fmap D (K $o F) = fmap D K $o fmap D F := idpath.
  Example D_rev {a b : D A} (p : a $== b)
    : fmap DF (p^$) = (fmap DF p)^$ := idpath.
  Example natural_proj : proj B $o fmap D F = F $o proj A := idpath.
  Example proj_incl : proj A $o incl A = Id A := idpath.
  Example incl_inverse : cate_fun (incl_natural A) = incl A := idpath.

  Fail Example incl_proj : incl A $o proj A = Id (D A) := idpath.
  Fail Example natural_incl : fmap D F $o incl A = incl B $o F := idpath.
  Example natural_incl_weak : fmap D F $o incl A $== incl B $o F
    := fun a => Id (rev (F a)).

  Definition reflects_and_preserves : IsSurjInj (fmap D F) <-> IsSurjInj F.
  Proof.
    assert (iA : IsSurjInj (proj A)) by exact surjinj_out.
    assert (iB : IsSurjInj (proj B)) by exact surjinj_out.
    exact (issurjinj_iff_commsq (A:=D A) (B:=D B) (C:=A) (D:=B)
             (F:=fmap D F) (G:=F) (H:=proj A) (K:=proj B)
             (fun a => Id (F (out a)))).
  Defined.

  (** On maps in the image, [incl] is strictly natural. This gives the comonad equations on objects and graph maps, without asserting any higher coherence. *)
  Example delta_natural
    : incl (D B) $o fmap D F = fmap D (fmap D F) $o incl (D A) := idpath.
  Example delta_counit : proj (D A) $o incl (D A) = Id (D A) := idpath.
  Example counit_delta : fmap D (proj A) $o incl (D A) = Id (D A) := idpath.
  Example delta_coassoc
    : fmap D (incl (D A)) $o incl (D A) = incl (D (D A)) $o incl (D A)
    := idpath.
End Laws.

(** Even the induced map on the 0-groupoids of graph maps is an equivalence in the same weak sense. *)
Definition local_map (A B : ZeroGpd) : Fun01 (A $-> B) (D A $-> D B)
  := Build_Fun01' (fmap D) (fun F G => fmap2 D).

Instance surjinj_local_map (A B : ZeroGpd) : IsSurjInj (local_map A B).
Proof.
  constructor.
  - intro F; exists (proj B $o F $o incl A).
    intro a; exact (Id (F a)).
  - intros F G p a; exact (fst (p (rev a))).
Defined.

(** ** Whiskering *)

(** Prewhiskering just reindexes components. Postwhiskering applies a graph map [K], which need not commute with the chosen reversal. [BooleanArrows.no_post] rules out fixing this just by changing [fmap2]. *)
Section Transformations.
  Context {A B C : ZeroGpd} {F G : A $-> B} (K : B $-> C) (p : F $== G).

  Example proj_trans : proj B $@L fmap2 D p = p $@R proj A := idpath.
  Example pre_trans (L : C $-> A)
    : fmap2 D (p $@R L) = fmap2 D p $@R fmap D L := idpath.
  Fail Example post_trans
    : fmap2 D (K $@L p) = fmap D K $@L fmap2 D p := idpath.
  Fail Example inv_trans : fmap2 D (p^$) = (fmap2 D p)^$ := idpath.
  Fail Example id_trans : fmap2 D (Id F) = Id (fmap D F) := idpath.

  Let k : Fun01 B C := K.
  Example post_trans_at (a : D A)
    (h : (fmap k (p (out a)))^$ = fmap k ((p (out a))^$))
    : fmap2 D (K $@L p) a = (fmap D K $@L fmap2 D p) a
    := ap (fun q => (fmap k (p (out a)), q)) h.
End Transformations.

(** If both transformations are supplied, no reversal in [B] is needed to assemble the pair. This changes the input, rather than strengthening [Is1Functor D]. *)
Definition paired {A B : ZeroGpd} {F G : A $-> B}
  (p : F $== G) (q : G $== F) : fmap D F $== fmap D G
  := fun x => (p (out x), q (out x)).

Section PairedLaws.
  Context {A B C : ZeroGpd} {F G H : A $-> B} (K : B $-> C)
    (p : F $== G) (q : G $== F) (r : G $== H) (s : H $== G).

  Example paired_pre (L : C $-> A)
    : paired (p $@R L) (q $@R L) = paired p q $@R fmap D L := idpath.
  Example paired_post
    : paired (K $@L p) (K $@L q) = fmap D K $@L paired p q := idpath.
  Example paired_comp : paired (p $@ r) (s $@ q) = paired p q $@ paired r s
    := idpath.
  Example paired_swap : paired q p = (paired p q)^$ := idpath.
  Example paired_id : paired (Id F) (Id F) = Id (fmap D F) := idpath.
End PairedLaws.

(** These calculations leave open how to organize a coherent higher structure with paired transformations or a restricted class of graph maps. In particular, the weak equivalence with the identity above is not a strictification theorem for 2-categories. *)

(** ** Moving across equivalences *)

(** For an equivalence mapped by [D], the inverse graph map preserves swapping, so the left-moving rule computes from the right-moving rule. Just completing the endpoints does not give the same computation. *)
Section Client.
  Context {A B : ZeroGpd} (e : A $<~> B).

  Fail Example old_dual {x : B} {y : A} (p : equiv_fun_0gpd e y $== x)
    : moveL_equiv_V_0gpd e p = (moveR_equiv_V_0gpd e (p^$))^$ := idpath.

  Example new_dual {x : D B} {y : D A} (p : equiv_fun_0gpd (emap D e) y $== x)
    : moveL_equiv_V_0gpd (emap D e) p = (moveR_equiv_V_0gpd (emap D e) (p^$))^$
    := idpath.

  Fail Example arbitrary_dual (u : D A $<~> D B)
    {x : D B} {y : D A} (p : equiv_fun_0gpd u y $== x)
    : moveL_equiv_V_0gpd u p = (moveR_equiv_V_0gpd u (p^$))^$ := idpath.

  (** [emap] rebuilds bi-invertibility using one inverse and inserts comparison cells via [fmap_retraction]. Since [D] preserves identities and composition by conversion, we can instead map both original witnesses directly. *)
  Definition direct : D A $<~> D B.
  Proof.
    snapply Build_Cat_BiInv.
    - exact (fmap D (cate_fun e)).
    - exact (Build_Cat_IsBiInv (f:=fmap D (cate_fun e))
               (fmap D (cat_equiv_inv e)) (fmap2 D (cat_eisretr e))
               (fmap D (cat_equiv_inv' e)) (fmap2 D (cat_eissect' e))).
  Defined.

  Example same_forward : cate_fun direct = cate_fun (emap D e) := idpath.
  Example same_inverse : cate_fun direct^-1$ = cate_fun (emap D e)^-1$ := idpath.
  Fail Example same_record : direct = emap D e := idpath.
  Example second_direct : cat_equiv_inv' direct = fmap D (cat_equiv_inv' e)
    := idpath.
  Fail Example second_emap
    : cat_equiv_inv' (emap D e) = fmap D (cat_equiv_inv' e) := idpath.

  Context {x : A} {y : B} (p : x $== equiv_fun_0gpd e^-1$ y).

  Example direct_move
    : fmap out (moveR_equiv_M_0gpd direct (x:=rev x) (y:=rev y) (fmap rev p))
      = moveR_equiv_M_0gpd e p := idpath.
  Fail Example emap_move
    : fmap out (moveR_equiv_M_0gpd (emap D e) (x:=rev x) (y:=rev y) (fmap rev p))
      = moveR_equiv_M_0gpd e p := idpath.
End Client.
