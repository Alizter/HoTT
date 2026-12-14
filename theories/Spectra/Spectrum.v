(** * Spectra *)

Require Import HoTT.Basics HoTT.Types.
Require Import Pointed WildCat.Core.

Local Open Scope nat_scope.
Local Open Scope path_scope.
Local Open Scope equiv_scope.
Local Open Scope pointed_scope.

(** ** Basic Definitions of Spectra *)

Record Prespectrum :=
  { deloop :> nat -> pType
    ; glue : forall n, deloop n ->* loops (deloop (n .+1)) }.

(** A family over a prespectrum specifies a pointed family at each level and a type of compatibility witnesses for sections at adjacent levels.  We retain these witnesses as data, since even for ordinary maps they need not be unique. *)
Record sFam@{i u |} (E : Prespectrum@{i}) := {
  sfam_level : forall n, pFam@{i u} (E n);
  sfam_glue : forall n, pForall@{u i} (E n) (sfam_level n) ->
    pForall@{u i} (E n.+1) (sfam_level n.+1) -> Type@{u}
}.
Arguments sfam_glue {E} _ _ _ _.
Coercion sfam_level : sFam >-> Funclass.

Definition sForall@{i u | i <= u} {E : Prespectrum@{i}} (P : sFam@{i u} E) : Type@{u}
  := { f : forall n, pForall@{u u} (E n) (P n) &
       forall n, sfam_glue P n (f n) (f n.+1) }.

(** The constant family has fiber [F n] everywhere over [E n].  Compatibility is a pointed homotopy witnessing commutativity of the structure square.  We form the pointed maps and squares in a common universe [u] so that we can compose them, and apply [loops] on [pType@{u}] in [v]. *)
Definition sfam_const@{i j u v | i <= u, j <= u, u < v}
  (E : Prespectrum@{i}) (F : Prespectrum@{j}) : sFam@{i u} E
  := Build_sFam@{i u} E (fun n => pfam_const@{u u} (F n))
       (fun n f g => pHomotopy@{u u} (pmap_compose@{u u u} (glue F n) f)
         (fmap@{v v u u} loops g o* glue E n)).

Definition PrespectrumMap@{i j u v | i <= u, j <= u, u < v}
  (E : Prespectrum@{i}) (F : Prespectrum@{j}) : Type@{u}
  := sForall (sfam_const@{i j u v} E F).

Class IsSpectrum (E : Prespectrum) :=
  is_equiv_glue :: forall n, IsEquiv (glue E n).

Definition equiv_glue (E : Prespectrum) `{IsSpectrum E}
: forall n, E n <~>* loops (E n.+1)
  := fun n => Build_pEquiv (glue E n) _.

Record Spectrum :=
  { to_prespectrum :> Prespectrum
    ; to_is_spectrum :: IsSpectrum to_prespectrum }.

(** ** Truncations of spectra *)

Definition strunc `{Univalence} (k : trunc_index) (E : Spectrum) : Spectrum.
Proof.
  simple refine (Build_Spectrum (Build_Prespectrum (fun n => pTr (trunc_index_inc k n) (E n)) _) _).
  - intros n.
    exact ((ptr_loops _ (E n.+1)) o*E (pequiv_ptr_functor _ (equiv_glue E n))).
  - intros n. unfold glue.
    rapply isequiv_compose.
Defined.
