From HoTT Require Import Basics Types.
From HoTT Require Import Algebra.Groups.Group Algebra.AbGroups.AbelianGroup.
From HoTT Require Import Homotopy.Cohomology Spaces.Spheres.

(** In particular, these are group isomorphisms, not just equivalences of the underlying types. *)
Definition cohomology_S0 `{Univalence} (G : AbGroup)
  : GroupIsomorphism (Cohomology 0 (psphere 0) G) G
  := cohomology_sn 0 G.

Definition cohomology_S1 `{Univalence} (G : AbGroup)
  : GroupIsomorphism (Cohomology 1 (psphere 1) G) G
  := cohomology_sn 1 G.
