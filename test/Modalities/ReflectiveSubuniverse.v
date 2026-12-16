From HoTT Require Import Basics Extensions Modalities.ReflectiveSubuniverse.

(** The inferred result level [i] need not be comparable with the reflector level [u]. *)
Definition test_ooextendable_O_inverts@{u a b z i |
    a <= u, b <= u, z <= u, a <= i, b <= i, z <= i}
  (O : ReflectiveSubuniverse@{u}) {A : Type@{a}} {B : Type@{b}}
  (f : A -> B) `{O_inverts O f} (Z : Type@{z}) `{In O Z}
  : ooExtendableAlong@{a b z i} f (fun _ => Z)
  := ooextendable_O_inverts O f Z.
