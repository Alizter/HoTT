From HoTT Require Import Basics Types.
Require Import Factorization HFiber Limits.Pullback.
Require Import Colimits.Coeq Colimits.Pushout Colimits.Colimit Colimits.Colimit_Sigma.
Require Import Diagrams.Diagram Diagrams.Sequence.
Require Import Homotopy.Join.Core Metatheory.PropTrunc.
Require Import Truncations.Core Universes.Smallness.

Local Open Scope path_scope.

(** * The join construction *)

(** Small types are closed under homotopy coequalizers. Work with the coequalizer directly so that the two resulting types need not lie in the same universe. *)
Local Definition issmall_coeq@{i j | i <= j} {A B : Type@{j}}
  (f g : A -> B) (sA : IsSmall@{i j} A) (sB : IsSmall@{i j} B)
  : IsSmall@{i j} (Coeq f g).
Proof.
  pose (eA := @equiv_smalltype _ sA).
  pose (eB := @equiv_smalltype _ sB).
  exists (Coeq (eB^-1 o f o eA) (eB^-1 o g o eA)).
  exact (equiv_functor_coeq' eA eB
    (fun a => eisretr eB (f (eA a))) (fun a => eisretr eB (g (eA a)))).
Defined.

Local Definition issmall_pushout@{i j | i <= j} {A B C : Type@{j}}
  (f : A -> B) (g : A -> C)
  (sA : IsSmall@{i j} A) (sB : IsSmall@{i j} B) (sC : IsSmall@{i j} C)
  : IsSmall@{i j} (Pushout f g).
Proof.
  apply (issmall_coeq _ _ sA).
  exists (smalltype B + smalltype C)%type.
  exact (equiv_functor_sum' (equiv_smalltype B) (equiv_smalltype C)).
Defined.

Local Definition issmall_seq_colimit@{i j | i <= j} (D : Sequence@{j j j})
  (sD : forall n, IsSmall@{i j} (D n))
  : IsSmall@{i j} (Colimit D).
Proof.
  unfold Colimit.
  assert (sV : IsSmall@{i j} (sig D)).
  { exact (sigma_closed_issmall _ (issmall_in@{i j} nat) sD). }
  apply issmall_coeq.
  - exact (sigma_closed_issmall _ sV
      (fun v => issmall_contr@{i j} _ (@contr_basedpaths@{j} nat (S v.1)))).
  - exact sV.
Defined.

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
Local Definition equiv_colimit_join_image `{Funext} {A X : Type}
  (f : A -> X)
  : Colimit (sigma_diagram (fun x => Join_seq (hfiber f x))) <~> himage f.
Proof.
  refine (_ oE colimit_unicity (iscolimit_colimit _) _).
  2: exact (iscolimit_sigma _ (fun x => iscolimit_colimit (Join_seq (hfiber f x)))).
  apply equiv_functor_sigma_id; intro x.
  srapply equiv_iff_hprop_uncurried; split.
  - exact ((equiv_PropTrunc_rec _ _)^-1 tr).
  - exact (Trunc_rec ptr_in).
Defined.

(** The homotopy image of a map from a small type into a locally small type is small. The size of the image is that of the domain and the chosen small path spaces, not that of the codomain. *)
Definition issmall_himage@{i j k | i <= j, i < k, j <= k}
  `{Funext} {A : Type@{i}} {X : Type@{j}} (f : A -> X)
  (ls : IsLocallySmall@{i j k} 1 X)
  : IsSmall@{i j} (himage f).
Proof.
  snrefine (issmall_equiv_issmall (equiv_colimit_join_image f) _).
  apply issmall_seq_colimit.
  assert (s0 : IsSmall@{i j} {x : X & hfiber f x}).
  { exact (issmall_equiv_issmall (equiv_fibration_replacement f) (issmall_in@{i i} A)). }
  intro n; induction n as [ | n IHn].
  - exact s0.
  - exact (issmall_sigma_join _ _ ls s0 IHn).
Defined.
