From HoTT Require Import Basics Types Spaces.No.Core.

Local Open Scope surreal_scope.

(** The inner computation laws accept input codes in different universes. *)
Section MixedCodes.
  Context `{Univalence}.
  Universes i a b.
  Constraint i < a, a < b.
  Context {S : OptionSort@{i}} {L R : Type@{i}}.
  Let N := GenNo S.
  Let A := {p : N -> HProp@{a} & {q : N -> HProp@{b} &
           (forall y : N, q y -> p y) *
           (forall y z : N, p y -> y <= z -> p z) *
           (forall y z : N, p y -> y < z -> q z) *
           (forall y z : N, q y -> y <= z -> q z)}}.
  Context (f : L -> A) (g : R -> A)
          (h : forall l r y, (g r).1 y -> (f l).2.1 y).

  Definition mixed_le := inner_cut_le f g h.
  Definition mixed_lt := inner_cut_lt f g h.
End MixedCodes.
