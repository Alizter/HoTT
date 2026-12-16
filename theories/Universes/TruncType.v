Require Import HoTT.Basics HoTT.Types.
Require Import HProp.

Generalizable Variables A B n f.

(** * Universes of truncated types

Now that we have the univalence axiom (from [Types/Universe]), we study further the universes [TruncType] of truncated types (including [hProp] and [hSet]) that were defined in [Basics/Trunc].  *)

(** ** Paths in [TruncType] *)

Section TruncType.
  Context `{Univalence}.

  Definition issig_trunctype {n : trunc_index}
    : { X : Type & IsTrunc n X } <~> TruncType n.
  Proof.
    issig.
  Defined.

  (** Keep the path universe [a] first and use the common carrier universe [b] for all endpoints. Cumulativity allows smaller packages as arguments. *)
  Definition equiv_path_trunctype'@{a b} {n : trunc_index}
    (A B : TruncType@{b} n)
    : @paths@{a} Type@{b} A B <~> @paths@{a} (TruncType@{b} n) A B.
  Proof.
    refine ((equiv_ap'@{a a} issig_trunctype@{a b}^-1 _ _)^-1 oE _).
    exact (equiv_path_sigma_hprop (_;_) (_;_)).
  Defined.

  #[export] Instance isequiv_ap_trunctype@{a b} {n : trunc_index}
    (A B : TruncType@{b} n)
    : IsEquiv (@ap@{a a} _ _ (@trunctype_type@{b} n) A B).
  Proof.
    srefine (isequiv_homotopic _^-1%equiv _).
    1: apply equiv_path_trunctype'.
    intros []; reflexivity.
  Defined.

  Definition equiv_path_trunctype@{a b} {n : trunc_index}
    (A B : TruncType@{b} n)
    : (A <~> B) <~> (A = B :> TruncType@{b} n)
    := equiv_path_trunctype'@{a b} _ _ oE equiv_path_universe _ _.

  Definition path_trunctype@{a b} {n : trunc_index} {A B : TruncType@{b} n}
    : A <~> B -> (A = B :> TruncType@{b} n)
    := equiv_path_trunctype@{a b} A B.

  #[export] Instance isequiv_path_trunctype@{a b} {n : trunc_index}
    {A B : TruncType@{b} n}
    : IsEquiv (@path_trunctype@{a b} n A B) := _.

  (** [path_trunctype] is functorial *)
  Definition path_trunctype_1@{a b} {n : trunc_index} {A : TruncType@{b} n}
    : path_trunctype@{a b} (equiv_idmap A) = idpath.
  Proof.
    unfold path_trunctype; simpl.
    rewrite (eta_path_universe_uncurried 1).
    rewrite path_sigma_hprop_1.
    reflexivity.
  Qed.

  Definition path_trunctype_V@{a b} {n : trunc_index}
    {A B : TruncType@{b} n} (f : A <~> B)
    : path_trunctype@{a b} f^-1 = (path_trunctype f)^.
  Proof.
    unfold path_trunctype; simpl.
    rewrite path_universe_V_uncurried.
    rewrite (path_sigma_hprop_V (path_universe_uncurried f)).
    refine (concat_p1 _ @ concat_1p _ @ _).
    refine (_ @ (ap inverse (concat_1p _))^ @ (ap inverse (concat_p1 _))^).
    exact (ap_V _ _).
  Qed.

  Definition path_trunctype_pp@{a b} {n : trunc_index}
    {A B C : TruncType@{b} n} (f : A <~> B) (g : B <~> C)
    : path_trunctype@{a b} (g oE f) = path_trunctype f @ path_trunctype g.
  Proof.
    unfold path_trunctype; simpl.
    rewrite path_universe_compose_uncurried.
    rewrite (path_sigma_hprop_pp (path_universe_uncurried f) _ _ (trunctype_istrunc B)).
    refine (concat_p1 _ @ concat_1p _ @ _).
    refine (_ @ (ap _ (concat_1p _))^ @ (ap _ (concat_p1 _))^).
    refine (_ @ (ap (fun z => z @ _) (concat_1p _))^ @ (ap (fun z => z @ _) (concat_p1 _))^).
    exact (ap_pp _ _ _).
  Qed.

  Definition ap_trunctype@{a b} {n : trunc_index}
    {A B : TruncType@{b} n} {f : A <~> B}
    : ap trunctype_type (path_trunctype@{a b} f) = path_universe_uncurried f.
  Proof.
    destruct A, B.
    cbn in *.
    cbn; destruct (path_universe_uncurried f).
    rewrite concat_1p, concat_p1.
    rewrite <- 2 ap_compose.
    apply ap_const.
  Qed.

  Definition path_hset {A B} := @path_trunctype 0 A B.
  Definition path_hprop {A B} := @path_trunctype (-1) A B.

  #[export] Instance istrunc_trunctype {n : trunc_index}
    : IsTrunc n.+1 (TruncType n) | 0.
  Proof.
    apply istrunc_S.
    intros A B.
    refine (istrunc_equiv_istrunc _ (equiv_path_trunctype@{i j} A B)).
    case n as [ | n'].
    - exact contr_equiv_contr_contr. (* The reason is different in this case. *)
    - exact istrunc_equiv.
  Defined.

  #[export] Instance isset_HProp : IsHSet HProp := _.

  #[export] Instance istrunc_sig_istrunc : forall n, IsTrunc n.+1 { A : Type & IsTrunc n A } | 0.
  Proof.
    intro n.
    exact (istrunc_equiv_istrunc _ issig_trunctype^-1).
  Defined.

  (** ** Some standard inhabitants *)

  Definition Unit_hp : HProp := (Build_HProp Unit).
  Definition False_hp : HProp := (Build_HProp Empty).
  Definition Negation_hp@{u v w | v <= u, w <= u} `{Funext}
    (hprop : HProp@{v}) : HProp@{u}
    := @Build_HProp@{u} (~hprop) (@istrunc_arrow@{v w u} _ _ _ _ _).
  (** We could continue with products etc *)

  (** ** The canonical map from [Bool] to [HProp] *)
  Definition is_true@{u} (b : Bool) : HProp@{u}
    := if b then Unit_hp@{u} else False_hp@{u}.

  (** ** Facts about [HProp]s using univalence *)

  #[export] Instance trunc_path_IsHProp X Y `{IsHProp Y}
  : IsHProp (X = Y).
  Proof.
    apply hprop_allpath.
    intros pf1 pf2.
    apply (equiv_inj (equiv_path X Y)).
    apply path_equiv, path_arrow.
    intros x; by apply path_ishprop.
  Qed.

  Definition path_iff_ishprop_uncurried `{IsHProp A, IsHProp B}
  : (A <-> B) -> A = B :> Type
    := @path_universe_uncurried _ A B o equiv_iff_hprop_uncurried.

  Definition path_iff_hprop_uncurried@{a b} {A B : HProp@{b}}
    : (A <-> B) -> A = B :> HProp@{b}
    := (@path_hprop@{a b} A B) o (@equiv_iff_hprop_uncurried A _ B _).

  #[export] Instance isequiv_path_iff_ishprop_uncurried `{IsHProp A, IsHProp B}
  : IsEquiv (@path_iff_ishprop_uncurried A _ B _) := _.

  #[export] Instance isequiv_path_iff_hprop_uncurried@{a b}
    {A B : HProp@{b}}
    : IsEquiv (@path_iff_hprop_uncurried@{a b} A B) := _.

  Definition path_iff_ishprop `{IsHProp A, IsHProp B}
  : (A -> B) -> (B -> A) -> A = B :> Type
    := fun f g => path_iff_ishprop_uncurried (f,g).

  Definition path_iff_hprop@{a b} {A B : HProp@{b}}
    : (A -> B) -> (B -> A) -> A = B :> HProp@{b}
    := fun f g => path_iff_hprop_uncurried@{a b} (f,g).

  Lemma equiv_path_iff_ishprop {A B : Type} `{IsHProp A, IsHProp B}
    : (A <-> B) <~> (A = B).
  Proof.
    exact (Build_Equiv _ _ path_iff_ishprop_uncurried _).
  Defined.

  Lemma equiv_path_iff_hprop {A B : HProp}
    : (A <-> B) <~> (A = B).
  Proof.
    exact (equiv_path_trunctype' _ _ oE equiv_path_iff_ishprop).
  Defined.

  (** An [HProp] cannot be not equal to [Unit_hp] and not equal to [False_hp]. *)
  Definition not_not_unit_and_not_empty_hprop@{a b | b < a} (P : HProp@{b})
    : ~ ((P <> Unit_hp@{b}) * (P <> False_hp@{b})).
  Proof.
    intros [h1 h2].
    apply (iff_contradiction (~ P)); constructor.
    - intro p. apply h1.
      exact (@path_iff_hprop@{a b} P Unit_hp@{b} (fun _ => tt) (fun _ => p)).
    - intro q. apply h2.
      exact (@path_iff_hprop@{a b} P False_hp@{b} q Empty_rec).
  Defined.

  (** Any map from [HProp] to a type with [~~]-stable paths that maps [Unit_hp] and [False_hp] to equal terms is weakly constant. *)
  Definition weaklyconstant_hprop_to_stable_paths'@{u a b | b < a}
    {A : Type@{u}} (F : HProp@{b} -> A)
    (s : forall x y : HProp@{b}, Stable (F x = F y))
    (h1 : F Unit_hp@{b} = F False_hp@{b})
    : forall (B : HProp@{b}), F B = F Unit_hp@{b}.
  Proof.
    intros B.
    apply (s B Unit_hp@{b}); intro h'.
    apply (not_not_unit_and_not_empty_hprop@{a b} B).
    split; intro p; apply h'.
    - exact (ap F p).
    - exact (ap F p @ h1^).
  Defined.

  Definition weaklyconstant_hprop_to_stable_paths@{u a b | b < a}
    {A : Type@{u}} (F : HProp@{b} -> A)
    (s : forall x y : HProp@{b}, Stable (F x = F y))
    (h1 : F Unit_hp@{b} = F False_hp@{b})
    : WeaklyConstant@{a u} F
    := fun B C => weaklyconstant_hprop_to_stable_paths'@{u a b} F s h1 B
                  @ (weaklyconstant_hprop_to_stable_paths'@{u a b} F s h1 C)^.

  Definition not_not_constant_family_hprop@{u a b | b < a}
    (P : HProp@{b} -> Type@{u})
    (p : P Unit_hp@{b}) (p' : P False_hp@{b}) (x : HProp@{b})
    : ~~P x.
  Proof.
    intro f.
    apply (not_not_unit_and_not_empty_hprop@{a b} x).
    split; intro h; apply f.
    - exact (h^ # p).
    - exact (h^ # p').
  Defined.

End TruncType.
