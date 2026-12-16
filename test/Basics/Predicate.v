From HoTT Require Import Basics.Overture Basics.Classes Basics.Predicate.

Section PredicateUniverses.
  Universes i j.
  Constraint i < j.

  (** Fix the predicate universes explicitly so cumulativity cannot hide a constraint between them. *)
  Succeed Check @pred_subset_moveR_equiv@{_ _ i j _ _ _ _ _ _}.
  Succeed Check @pred_subset_moveR_equiv@{_ _ j i _ _ _ _ _ _}.

  (** At a common universe, the result is definitionally equal to the original proof. *)
  Context {A B : Type} (f : A <~> B)
    (P : B -> Type@{i}) (Q : A -> Type@{i}).

  Goal @pred_subset_moveR_equiv A B P Q f = pointwise_moveR_equiv _ f P Q.
  Proof.
    reflexivity.
  Qed.
End PredicateUniverses.
