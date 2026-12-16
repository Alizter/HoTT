From HoTT Require Import Basics.Overture Types.Universe.
From HoTT.Classes Require Import
  interfaces.canonical_names interfaces.abstract_algebra
  interfaces.naturals interfaces.integers implementations.natpair_integers.

Import NatPair.Instances.

(* The target semirings for initiality may live strictly above [N]. *)
Section MixedUniverses.
  Universe i j.
  Constraint i < j.
  Context `{Funext} `{Univalence} (N : Type@{i})
    `{Naturals@{i i i i i i i j} N} `{!NatDistance N}.

  Goal IntAbs (NatPair.Z@{i j} N) N.
  Proof. exact _. Qed.

  Goal ZeroProduct (NatPair.Z@{i j} N).
  Proof. exact _. Qed.

  Goal IsIntegralDomain (NatPair.Z@{i j} N).
  Proof. exact _. Qed.
End MixedUniverses.
