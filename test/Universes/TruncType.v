From HoTT Require Import Basics Types Universes.TruncType.

Section CumulativeTruncType.
  Universes i j k.
  Constraint i < j, j < k.
  Context (n : trunc_index) (P : TruncType@{i} n) (Q : TruncType@{j} n).

  Check (Q = P).
  Check (fun A : HProp@{i} => (A : HProp@{j})).
  Check (fun A : HSet@{i} => (A : HSet@{j})).
  Fail Check (Q : TruncType@{i} n).
  Fail Check (TruncType@{i} n : Type@{i}).

  Definition same_carrier : trunctype_type@{j} P = trunctype_type@{i} P
    := idpath.
  Definition same_truncation : trunctype_istrunc@{j} P = trunctype_istrunc@{i} P
    := idpath.

  (** The path universe comes before the carrier universe. *)
  Context `{Univalence}.
  Check (equiv_path_trunctype'@{k j} Q P).
  Check (equiv_path_trunctype@{k j} P Q).
  Check (@path_trunctype@{j i} _ n P P).
  Check (@isequiv_ap_trunctype@{k j} _ n Q P).
  Check (@isequiv_path_trunctype@{k j} _ n P Q).
  Check (@path_trunctype_V@{k j} _ n Q P).
  Check (@path_trunctype_pp@{k j} _ n P Q P).
  Definition mixed_path : IsEquiv (@path_trunctype@{k j} _ n Q P) := _.

  (** Preserve explicit universe applications of the [HProp] helpers. *)
  Check Negation_hp@{j i i}.
  Check Negation_hp@{i i i}.
  Check is_true@{i}.
  Check (@not_not_unit_and_not_empty_hprop@{k j} _).
  Check (@weaklyconstant_hprop_to_stable_paths'@{i k j} _).
  Check (@weaklyconstant_hprop_to_stable_paths@{i k j} _).
  Check (@not_not_constant_family_hprop@{i k j} _).
End CumulativeTruncType.
