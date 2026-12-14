From HoTT Require Import Basics Colimits.Pushout.
From HoTT Require Import Colimits.PushoutThreeByThree.
Local Open Scope path_scope.

Section FullPointwiseThreeByThree.
  Context {A00 A02 A04 A20 A22 A24 A40 A42 A44 : Type}
    {f01 : A02 -> A00} {f03 : A02 -> A04}
    {f10 : A20 -> A00} {f12 : A22 -> A02} {f14 : A24 -> A04}
    {f21 : A22 -> A20} {f23 : A22 -> A24}
    {f30 : A20 -> A40} {f32 : A22 -> A42} {f34 : A24 -> A44}
    {f41 : A42 -> A40} {f43 : A42 -> A44}
    (H11 : f01 o f12 == f10 o f21) (H13 : f03 o f12 == f14 o f23)
    (H31 : f41 o f32 == f30 o f21) (H33 : f43 o f32 == f34 o f23).

  Let J11 := fun a => (H11 a)^.
  Let J13 := fun a => (H31 a)^.
  Let J31 := fun a => (H13 a)^.
  Let J33 := fun a => (H33 a)^.
  Let left := functor_pushout f21 f01 f41 H11 H31.
  Let right := functor_pushout f23 f03 f43 H13 H33.
  Let top := functor_pushout f12 f10 f14 J11 J31.
  Let bot := functor_pushout f32 f30 f34 J13 J33.
  Let R := Pushout top bot.
  Let C := Pushout left right.


  Let comparison : R <~> C := equiv_pushout_three_by_three H11 H13 H31 H33.

  Lemma equiv_pushout_three_by_three_nf_corner00 (a : A00)
    : comparison (pushl (pushl a)) = pushl (pushl a).
  Proof. reflexivity. Defined.

  Lemma equiv_pushout_three_by_three_nf_corner04 (a : A04)
    : comparison (pushl (pushr a)) = pushr (pushl a).
  Proof. reflexivity. Defined.

  Lemma equiv_pushout_three_by_three_nf_corner40 (a : A40)
    : comparison (pushr (pushl a)) = pushl (pushr a).
  Proof. reflexivity. Defined.

  Lemma equiv_pushout_three_by_three_nf_corner44 (a : A44)
    : comparison (pushr (pushr a)) = pushr (pushr a).
  Proof. reflexivity. Defined.

  Definition reverse_corner00 (a : A00)
    : comparison^-1 (pushl (pushl a)) = pushl (pushl a) := idpath.
  Definition reverse_corner04 (a : A04)
    : comparison^-1 (pushr (pushl a)) = pushl (pushr a) := idpath.
  Definition reverse_corner40 (a : A40)
    : comparison^-1 (pushl (pushr a)) = pushr (pushl a) := idpath.
  Definition reverse_corner44 (a : A44)
    : comparison^-1 (pushr (pushr a)) = pushr (pushr a) := idpath.

End FullPointwiseThreeByThree.
Print Assumptions equiv_pushout_three_by_three.
