From HoTT Require Import Basics Types.Bool Types.Paths Types.Arrow.
From HoTT Require Import Types.Equiv Types.Universe Universes.TruncType Spaces.Circle.
From HoTT.WildCat Require Import Core Paths.
From HoTT_Contrib.WildCat.CoherentPairs Require Import CoherentPair.

(** * When the two-equation projection cannot be an equivalence *)

(** Unlike failed conversion checks, these are negations proved under univalence. They concern the specific first projection, not all possible presentations of reversal. *)

(** ** Strict reversal alone is not enough *)

(** A one-object [Is0Gpd] can have [Type] as its hom and the identity as reversal. Even though double reversal already computes, storing both equations adds a choice of loop in [Type]. This example requires no groupoid laws for composition. *)
Section StrictReversal.
  Local Instance graph_types : IsGraph Unit
    := Build_IsGraph Unit (fun _ _ => Type).

  Local Instance cat_types : Is01Cat Unit
    := Build_Is01Cat Unit _ (fun _ => Unit) (fun _ _ _ X Y => X * Y)%type.

  Local Instance gpd_types : Is0Gpd Unit
    := {| gpd_rev := fun _ _ X => X |}.

  Definition not_isequiv_pr1_types `{Univalence}
    : ~ IsEquiv (@pr1 _ (fun f : tt $-> tt => PairData f))
    := fun e => not_hset_Type (hset_isequiv_pr1_pair tt tt e).
End StrictReversal.

(** ** A counterexample in a wild 1-groupoid *)

Section CircleCounterexample.
  Context `{Univalence}.

  (** The generating loop extends to a homotopy of the identity with itself: conjugation by [loop] fixes [loop]. *)
  Definition twist : forall x : Circle, x = x
    := Circle_ind (fun x => x = x) loop
         (transport_paths_lr _ _ @ whiskerR (concat_Vp _) _ @ concat_1p _).

  (** The double cover with monodromy [negb] distinguishes [loop] from reflexivity by transporting [false]. *)
  Definition loop_ne_idpath : loop <> 1.
  Proof.
    intro h; apply true_ne_false.
    pose (p := path_universe equiv_negb).
    pose (q := (Circle_rec_beta_loop Type Bool p)^
                 @ ap (ap (Circle_rec Type Bool p)) h).
    exact ((transport_path_universe equiv_negb false)^
             @ ap (fun s => transport idmap s false) q).
  Defined.

  (** If the self-equivalences formed a set, the identity equivalence would have a proposition of loops. By function extensionality these correspond to self-homotopies, yet [twist] and the constant reflexivity homotopy disagree at [base]. *)
  Definition not_hset_circle_equiv : ~ IsHSet (Circle <~> Circle).
  Proof.
    intro S.
    pose (i := equiv_idmap Circle).
    pose (e := equiv_path_equiv i i oE equiv_path_arrow i i).
    apply loop_ne_idpath.
    refine (ap (fun h => h base) (_ : twist = (fun x => 1))).
    apply (equiv_inj e), path_ishprop.
  Defined.

  (** Take the path groupoid of the universe of 1-types. By univalence the endomorphisms of the circle are its self-equivalences. They are not a set, so the two-equation projection fails. But the universe is a 2-type, so the coherent projection works at exactly the same object. *)
  Let U := TruncType 1.
  Let C : U := Build_TruncType 1 Circle.
  Local Instance paths_U : IsGraph U := isgraph_paths U.

  Definition not_isequiv_pr1_circle
    : ~ IsEquiv (@pr1 _ (fun f : C $-> C => PairData f)).
  Proof.
    intro e; apply not_hset_circle_equiv.
    pose (S := hset_isequiv_pr1_pair C C e).
    exact (istrunc_equiv_istrunc _ (equiv_path_trunctype C C)^-1).
  Defined.

  Definition equiv_coherent_circle
    : @CoherentPair U (isgraph_paths U) (is01cat_paths U)
        (is0gpd_paths U) (@inv_V U) C C <~> (C = C :> U)
    := paired_paths C C.
End CircleCounterexample.
