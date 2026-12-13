From HoTT Require Import Basics Types.
From HoTT Require Import Diagrams.Graph Diagrams.Diagram Diagrams.Sequence
  Diagrams.Cocone Colimits.Colimit.

Section SequenceUniverses.
  Universes l i h.
  Constraint l < i.
  Constraint i < h.

  Local Definition constant_seq (A : Type@{i}) : Sequence@{i}
    := Build_Sequence@{i} (fun _ => A) (fun _ x => x).

  Definition same_carrier (A : Type@{i}) : Type@{i} :=
    Colimit (constant_seq A).

  Definition rec_lower (A : Type@{i}) (B : Type@{l}) (f : A -> B)
    : same_carrier A -> B.
  Proof.
    refine (Colimit_rec (D:=constant_seq A) B _).
    refine (Build_Cocone (fun _ => f) _).
    intros n m [] x; reflexivity.
  Defined.

  Definition rec_higher (A : Type@{i}) (B : Type@{h}) (f : A -> B)
    : same_carrier A -> B.
  Proof.
    refine (Colimit_rec (D:=constant_seq A) B _).
    refine (Build_Cocone (fun _ => f) _).
    intros n m [] x; reflexivity.
  Defined.
End SequenceUniverses.
