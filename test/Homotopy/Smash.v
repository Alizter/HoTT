From HoTT Require Import Basics.Overture Homotopy.Smash.

(** The factors of a smash product can live in different universes, in either order. *)
Section MixedUniverses.
  Universes u v w.
  Constraint u < v, v < w.
  Context (X : pType@{u}) (Y : pType@{v}).

  Succeed Check @glue@{u v w} X Y.
  Succeed Check @glue@{v u w} Y X.
  Succeed Check @Smash_ind@{u v w w} X Y.
  Succeed Check @Smash_ind@{v u w w} Y X.
  Succeed Check @Smash_rec@{u v w w} X Y.
  Succeed Check @Smash_rec@{v u w w} Y X.
  Succeed Check @Smash_ind_beta_glue@{u v w w} X Y.
  Succeed Check @Smash_rec_beta_glue@{v u w w} Y X.
End MixedUniverses.
