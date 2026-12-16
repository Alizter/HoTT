Require Import HoTT.Metatheory.Nat.

(** The target universe may be smaller or larger than that of [N]. *)
Section MixedLevels.
  Universes s u p x nr.
  Constraint s < u, u < p, p < x, x < nr.
  Succeed Check @N_rec@{s u p s nr}.
  Succeed Check @N_rec@{s u p x nr}.
  Succeed Check @contr_NRec@{s u p x nr}.
End MixedLevels.
