From HoTT Require Import Basics Types.
From HoTT Require Import Factorization Homotopy.JoinConstruction Truncations.Core Universes.Smallness Modalities.Separated.

(** The smallness universe must stay strictly below that of the codomain. *)
Definition join_construction_universes@{i j | i < j}
  `{Funext} {A : Type@{i}} {X : Type@{j}} (f : A -> X)
  (ls : IsLocallySmall@{i j j} 1 X)
  : IsSmall@{i j} (himage f)
  := issmall_himage f ls.

Print Assumptions join_construction_universes.

Print Assumptions SepO_lex_leq.
