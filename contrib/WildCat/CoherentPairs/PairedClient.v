From HoTT Require Import Basics Types.Sigma.
From HoTT.WildCat Require Import Core NatTrans Paths.
From HoTT_Contrib.WildCat.CoherentPairs Require Import CoherentPair.

(** * A wild 1-groupoid of coherent path pairs *)

(** Use a wrapper so that the new homs do not compete with the ordinary path groupoid on [A]. *)
Record Obj (A : Type) := { val : A }.
Arguments val {_} _.

Section PairedPaths.
  Context {A : Type}.
  Local Abbreviation PairedPath :=
    (@CoherentPair A (isgraph_paths A) (is01cat_paths A)
       (is0gpd_paths A) (@inv_V A)).
  Local Abbreviation path_mate :=
    (@mate A (isgraph_paths A) (is01cat_paths A)
       (is0gpd_paths A) (@inv_V A) _ _ _ _).
  Local Abbreviation flip :=
    (@turn A (isgraph_paths A) (is01cat_paths A)
       (is0gpd_paths A) (@inv_V A) _ _).

  (** ** Composition before truncation *)

  (** Given the reversal equations for two paths, obtain one for their concatenation. *)
  Definition reverse_concat {a b c : A} {p : a = b} {q : b = c}
    {p' : b = a} {q' : c = b} (r : p^ = p') (s : q^ = q')
    : (p @ q)^ = q' @ p'
    := inv_pp _ _ @ (s @@ r).

  (** The composite of the backward equations is the mate of the composite of the forward equations. Only one comparison from each input is needed for this direction; the other two are used when we reverse the roles. *)
  Definition mate_reverse_concat {a b c : A}
    (x : PairedPath a b) (y : PairedPath b c)
    : path_mate (reverse_concat x.2.2.1 y.2.2.1)
      = reverse_concat y.2.2.2.1 x.2.2.2.1.
  Proof.
    destruct x as [p [p' [r [r' [t u]]]]].
    destruct y as [q [q' [s [s' [v w]]]]].
    destruct r, s, t, v, p, q; reflexivity.
  Defined.

  Definition paired_concat {a b c : A}
    (x : PairedPath a b) (y : PairedPath b c) : PairedPath a c
    := (x.1 @ y.1; y.2.1 @ x.2.1;
          reverse_concat x.2.2.1 y.2.2.1;
          reverse_concat y.2.2.2.1 x.2.2.2.1;
          (mate_reverse_concat x y, mate_reverse_concat (flip y) (flip x))).

  Definition flip_concat {a b c : A}
    (x : PairedPath a b) (y : PairedPath b c)
    : flip (paired_concat x y) = paired_concat (flip y) (flip x) := idpath.

  Definition paired_id (a : A) : PairedPath a a := (1; 1; 1; 1; (1, 1)).

  Local Instance graph_paired : IsGraph (Obj A)
    := Build_IsGraph _ (fun a b => PairedPath (val a) (val b)).

  Local Instance is01cat_paired : Is01Cat (Obj A)
    := Build_Is01Cat _ _ (fun a => paired_id (val a))
         (fun _ _ _ g f => paired_concat f g).

  Local Instance is0gpd_paired : Is0Gpd (Obj A)
    := {| gpd_rev := fun _ _ f => flip f |}.

  Local Instance is2graph_paired : Is2Graph (Obj A) := is2graph_paths _.

  (** ** The groupoid laws for a 2-type *)

  (** Here we use truncation for the first time. Projection is an equivalence, so we can lift the path groupoid laws from the forward components. For the inverse laws we also use the stored equation identifying the backward path with the inverse. *)
  Context `{!IsTrunc 2 A}.

  Definition path_paired {a b : A} (x y : PairedPath a b)
    : x.1 = y.1 -> x = y
    := equiv_inj (paired_paths a b) (x:=x) (y:=y).

  Local Instance is1cat_paired : Is1Cat (Obj A).
  Proof.
    srapply Build_Is1Cat'.
    - intros a b c d f g h; apply path_paired, concat_p_pp.
    - intros a b f; apply path_paired, concat_p1.
    - intros a b f; apply path_paired, concat_1p.
  Defined.

  Local Instance is1gpd_paired : Is1Gpd (Obj A).
  Proof.
    srapply Build_Is1Gpd; intros a b f; apply path_paired.
    - exact (whiskerL f.1 f.2.2.1^ @ concat_pV f.1).
    - exact (whiskerR f.2.2.1^ f.1 @ concat_Vp f.1).
  Defined.

  (** ** What computes for pointed transformations? *)

  Context {B : Type} `{Is1Cat B, !IsPointed B, !IsPointed (Obj A)}.

  (** Since [flip] reverses composition and squares to the identity by computation, applying it to the basepoint path already gives the required endpoints. *)
  Definition flip_pt {F G : B -->* Obj A} (h : F $=>* G) : G $=>* F
    := (fun x => flip (h.1 x); ap flip h.2).

  Definition flip_pt_twice_components {F G : B -->* Obj A} (h : F $=>* G)
    : (flip_pt (flip_pt h)).1 = h.1 := idpath.

  (** The basepoint witness becomes [ap flip (ap flip h.2)]. This is not convertible to [h.2], but functoriality of [ap] gives the missing path. *)
  Fail Definition flip_pt_twice_strict {F G : B -->* Obj A} (h : F $=>* G)
    : flip_pt (flip_pt h) = h := idpath.

  Definition flip_pt_twice {F G : B -->* Obj A} (h : F $=>* G)
    : flip_pt (flip_pt h) = h.
  Proof.
    refine (path_sigma _ (flip_pt (flip_pt h)) h 1 _).
    exact ((ap_compose flip flip h.2)^ @ ap_idmap h.2).
  Defined.
End PairedPaths.
