From HoTT Require Import Basics Types.
Require Import HFiber Limits.Pullback.
Require Import Colimits.Coeq Colimits.Pushout Colimits.Colimit Colimits.Colimit_Sigma Colimits.Sequential.
Require Import Homotopy.Join.Core Metatheory.PropTrunc.
Require Import Truncations.Core Universes.Smallness.

Local Open Scope path_scope.

(** * The join construction *)

(** If [X] is locally small, the total space of a pointwise join of two families with small total spaces is again small. The apex of the resulting pushout is the pullback of the two projections to [X]. *)
Local Definition issmall_sigma_join@{i j k | i <= j, i < k, j <= k}
  {X : Type@{j}} (P Q : X -> Type@{j})
  (ls : IsLocallySmall@{i j k} 1 X)
  (sP : IsSmall@{i j} (sig P)) (sQ : IsSmall@{i j} (sig Q))
  : IsSmall@{i j} {x : X & Join (P x) (Q x)}.
Proof.
  snrefine (issmall_equiv_issmall
    (equiv_sigma_pushout (fun x => (P x * Q x)%type) P Q
      (fun x => @fst (P x) (Q x)) (fun x => @snd (P x) (Q x)))^-1 _).
  apply issmall_pushout; [ | exact sP | exact sQ].
  snrefine (issmall_equiv_issmall (equiv_sigprod_pullback P Q)^-1 _).
  unfold Pullback.
  exact (sigma_closed_issmall _ sP
    (fun p => sigma_closed_issmall _ sQ (fun q => ls p.1 q.1))).
Defined.

(** The colimit of the pointwise join powers of the fibers computes the homotopy image. *)
Local Definition equiv_colimit_join_image {A X : Type}
  (f : A -> X)
  : Colimit (sigma_diagram (fun x => Join_seq (hfiber f x))) <~> {x : X & Trunc (-1) (hfiber f x)}.
Proof.
  refine (_ oE (equiv_sigma_colimit (fun x => Join_seq (hfiber f x)))^-1).
  apply equiv_functor_sigma_id; intro x.
  srapply equiv_iff_hprop_uncurried; split.
  - exact (proptrunc_rec tr).
  - exact (Trunc_rec ptr_in).
Defined.

(** The homotopy image of a map from a small type into a locally small type is small. The size of the image is that of the domain and the chosen small path spaces, not that of the codomain. We state the result for the carrier directly, so its proof does not depend on the bundled modal factorization. *)
Definition issmall_himage@{i j k | i <= j, i < k, j <= k}
  {A : Type@{i}} {X : Type@{j}} (f : A -> X)
  (ls : IsLocallySmall@{i j k} 1 X)
  : IsSmall@{i j} {x : X & Trunc (-1) (hfiber f x)}.
Proof.
  snrefine (issmall_equiv_issmall (equiv_colimit_join_image f) _).
  apply issmall_seq_colimit.
  assert (s0 : IsSmall@{i j} {x : X & hfiber f x}).
  { exact (issmall_equiv_issmall (equiv_fibration_replacement f) (issmall_in@{i i} A)). }
  intro n; induction n as [ | n IHn].
  - exact s0.
  - exact (issmall_sigma_join _ _ ls s0 IHn).
Defined.

(** If the gluing type is small and the type of points is locally small, the coequalizer is locally small. *)
Definition islocallysmall_coeq@{i j k u | i <= j, i < k, j <= k, j < u}
  `{Univalence} {A B : Type@{j}} (f g : A -> B)
  (sA : IsSmall@{i j} A) (lsB : IsLocallySmall@{i j k} 1 B)
  : IsLocallySmall@{i j k} 1 (Coeq f g).
Proof.
  srapply Coeq_ind_hprop; intro x.
  srapply Coeq_ind_hprop; intro y.
  (* Restrict to the image containing both endpoints and all the gluing data. *)
  pose (e := equiv_smalltype A).
  pose (h := sum_rec@{i i j} B (sum_rec B (f o e) (g o e)) (Bool_rec B x y)).
  pose (P := fun b => Trunc (-1) (hfiber h b)).
  assert (pf : forall a, P (f a)).
  { intro a; exact (tr (inl (inl (e^-1 a)); ap f (eisretr e a))). }
  assert (pg : forall a, P (g a)).
  { intro a; exact (tr (inl (inr (e^-1 a)); ap g (eisretr e a))). }
  (* Membership descends since it holds at both ends of every gluing path. *)
  pose (D := Build_cDescent B A f g P
    (fun a => equiv_iff_hprop (fun _ => pg a) (fun _ => pf a))).
  assert (hp : forall w, IsHProp (fam_cdescent D w)).
  { srapply Coeq_ind_hprop; intro b; exact (istrunc_truncation _ _). }
  (* Flattening now presents the subtype as a coequalizer of small types. *)
  assert (s : IsSmall@{i j} (sig (fam_cdescent D))).
  { snrefine (issmall_equiv_issmall (equiv_cd_flatten D)^-1 _).
    apply issmall_coeq.
    - apply sigma_closed_issmall; [ exact sA | ].
      intro a; exact (issmall_contr _ (contr_inhabited_hprop _ (pf a))).
    - exact (issmall_himage h lsB). }
  pose (x' := flatten_cd D (a:=x) (tr (inr true; 1))).
  pose (y' := flatten_cd D (a:=y) (tr (inr false; 1))).
  exact (issmall_equiv_issmall (equiv_path_sigma_hprop (HP:=hp) x' y')^-1
    (islocallysmall_issmall 1 _ s x' y')).
Defined.
