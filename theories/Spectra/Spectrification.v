Require Import Basics.Overture Basics.Nat Basics.Tactics.
Require Import Types.Universe WildCat.Core WildCat.Square.
Require Colimits.Sequential.
Require Import Pointed.Core Pointed.Loops Pointed.pEquiv
  Pointed.pSequential Pointed.pSequentialMaps Pointed.pSequentialLoops.
Require Import Pointed.pSequentialNaturality.
Require Import Spectra.Spectrum.

Local Open Scope pointed_scope.
Local Open Scope nat_scope.

(** * Spectrification *)

(** At level [n] we take the sequential colimit of [X n], [loops (X n.+1)], and so on.  Recursing on the number of loops makes the tail of the sequence definitionally the looped sequence at the next level, including the transition maps. *)
Fixpoint spectrification_term@{u |} (X : Prespectrum@{u}) (k n : nat)
  : pType@{u} :=
  match k with
  | O => X n
  | S k' => loops (spectrification_term X k' n.+1)
  end.

Definition spectrification_step@{u v | u < v} (X : Prespectrum@{u}) (k : nat)
  : forall n, spectrification_term X k n ->* spectrification_term X k.+1 n.
Proof.
  induction k as [|k ih].
  - exact (glue X).
  - exact (fun n => fmap@{v v u u} loops (ih n.+1)).
Defined.

Definition spectrification_tower@{u v | u < v} (X : Prespectrum@{u}) (n : nat)
  : pSequence@{u}
  := Build_pSequence (fun k => spectrification_term X k n)
       (fun k => spectrification_step@{u v} X k n).

(** Drop the first stage, then compare the colimit of loops with the loops of the colimit.  Neither operation requires univalence. *)
Definition spectrification_prespectrum@{u v | u < v} (X : Prespectrum@{u})
  : Prespectrum@{u}
  := let T := spectrification_tower@{u v} X in
     Build_Prespectrum (fun n => pSeqColimit (T n))
       (fun n => pseq_colimit_loops@{u v} (T n.+1)
         o* (pequiv_pseq_colimit_succ (T n))^-1*).

(** Univalence is used to show that the loop comparison is an equivalence. *)
Instance isspectrum_spectrification@{u v | u < v} `{Univalence} (X : Prespectrum@{u})
  : IsSpectrum (spectrification_prespectrum@{u v} X).
Proof.
  intro n. pose (T := spectrification_tower@{u v} X).
  exact (equiv_isequiv (pequiv_pseq_colimit_loops@{u v} (T n.+1)
    o*E (pequiv_pseq_colimit_succ (T n))^-1*)).
Defined.

Definition spectrify@{u v | u < v} `{Univalence} (X : Prespectrum@{u})
  : Spectrum@{u}
  := Build_Spectrum (spectrification_prespectrum@{u v} X) _.

(** The zeroth injections give a map of prespectra.  After moving the tail equivalence across the square, the required homotopy is the first gluing path of the tower. *)
Definition spectrification_unit@{u v | u < v} (X : Prespectrum@{u})
  : PrespectrumMap@{u u u v} X (spectrification_prespectrum@{u v} X).
Proof.
  pose (T := spectrification_tower@{u v} X).
  snrefine (fun n => pseq_inj (T n) 0; _).
  intro n.
  pose (e := pequiv_pseq_colimit_succ (T n)).
  pose (c := pseq_colimit_loops@{u v} (T n.+1)).
  (** Both [e] and [c] compute on the zeroth injection.  Its basepoint path is reflexive, so in each case [pmap_precompose_idmap] supplies the pointedness coherence. *)
  refine (pmap_compose_assoc c e^-1* _ @* _).
  refine (pmap_postwhisker c (moveR_pequiv_Vf e
    (pseq_inj (pseq_succ (T n)) 0 o* glue X n) _ _) @* _).
  - refine ((pseq_glue (T n) 0)^* @* _).
    refine (_ @* pmap_compose_assoc _ _ _).
    exact (pmap_prewhisker (glue X n)
      (pmap_precompose_idmap (pseq_inj (T n) 1))^*).
  - refine ((pmap_compose_assoc _ _ _)^* @* _).
    apply pmap_prewhisker.
    exact (pmap_precompose_idmap (fmap loops (pseq_inj (T n.+1) 0))).
Defined.

(** If [X] is already a spectrum, every step of the tower is an equivalence. *)
Instance isequiv_spectrification_step@{u v | u < v} (X : Prespectrum@{u})
  `{IsSpectrum X} (k n : nat) : IsEquiv (spectrification_step@{u v} X k n).
Proof.
  revert n. induction k as [|k ih].
  - exact is_equiv_glue.
  - intro n.
    exact (equiv_isequiv (pequiv_fmap_loops
      (Build_pEquiv (spectrification_step@{u v} X k n.+1) (ih n.+1)))).
Defined.

(** Thus the unit is a levelwise equivalence on spectra. *)
Instance isequiv_spectrification_unit@{u v | u < v}
  (X : Prespectrum@{u}) `{IsSpectrum X} (n : nat)
  : IsEquiv ((spectrification_unit@{u v} X).1 n).
Proof.
  exact (Sequential.isequiv_inj_seq@{u v}
    (A := sequence_psequence (spectrification_tower@{u v} X n)) 0
    (fun k => isequiv_spectrification_step@{u v} X k n)).
Defined.

(** ** Maps of spectrification towers *)

(** As with the towers themselves, recursion on [k] makes the tail of the induced map definitionally the loop of the map at the next level. *)
Definition spectrification_map_term@{i j u v | i <= u, j <= u, u < v}
  {X : Prespectrum@{i}} {Y : Prespectrum@{j}} (f : PrespectrumMap@{i j u v} X Y)
  (k : nat) : forall n, spectrification_term X k n ->* spectrification_term Y k n.
Proof.
  induction k as [|k ih].
  - exact f.1.
  - exact (fun n => fmap@{v v u u} loops (ih n.+1)).
Defined.

Definition spectrification_map_step@{i j u v | i <= u, j <= u, u < v}
  {X : Prespectrum@{i}} {Y : Prespectrum@{j}} (f : PrespectrumMap@{i j u v} X Y)
  (k : nat) : forall n,
    spectrification_step@{j v} Y k n o* spectrification_map_term f k n
      ==* spectrification_map_term f k.+1 n o* spectrification_step@{i v} X k n.
Proof.
  induction k as [|k ih] using nat_rect@{u}.
  - exact f.2.
  - intro n. exact (fmap_square@{v Set Set u u v u u} loops (ih n.+1)).
Defined.

Definition spectrification_map_tower@{i j u v | i <= u, j <= u, u < v}
  {X : Prespectrum@{i}} {Y : Prespectrum@{j}} (f : PrespectrumMap@{i j u v} X Y)
  (n : nat)
  : pSequenceMap (spectrification_tower@{i v} X n) (spectrification_tower@{j v} Y n).
Proof.
  snapply Build_pSequenceMap.
  - exact (fun k => spectrification_map_term f k n).
  - exact (fun k => spectrification_map_step f k n).
Defined.

(** Paste the inverse of the shift square with the loop comparison square.  The tail of the tower map is definitionally the looped tower map at the next level. *)
Definition spectrification_map@{i j u v | i <= u, j <= u, u < v}
  {X : Prespectrum@{i}} {Y : Prespectrum@{j}}
  (f : PrespectrumMap@{i j u v} X Y)
  : PrespectrumMap@{i j u v} (spectrification_prespectrum@{i v} X)
      (spectrification_prespectrum@{j v} Y).
Proof.
  snrefine (fun n => functor_pseq_colimit (spectrification_map_tower f n); _).
  intro n.
  exact (vconcat@{v u u} (A:=pType@{u})
    (vinverse@{v u u u u} (A:=pType@{u})
      (pequiv_pseq_colimit_succ (spectrification_tower@{i v} X n))
      (pequiv_pseq_colimit_succ (spectrification_tower@{j v} Y n))
      (functor_pseq_colimit_succ (spectrification_map_tower f n))^*)
    (pseq_colimit_loops_natural@{i j u v} (spectrification_map_tower f n.+1))).
Defined.

(** Naturality of the unit at a single level is the computation rule on the zeroth injection. *)
Definition spectrification_unit_natural_level@{i j u v | i <= u, j <= u, u < v}
  {X : Prespectrum@{i}} {Y : Prespectrum@{j}}
  (f : PrespectrumMap@{i j u v} X Y) (n : nat)
  : (spectrification_map f).1 n o* (spectrification_unit@{i v} X).1 n
    ==* (spectrification_unit@{j v} Y).1 n o* f.1 n.
Proof.
  pose (m := spectrification_map_tower f n).
  exact (pseq_colimit_rec_inj (A:=spectrification_tower X n)
    (fun k => pseq_inj (spectrification_tower Y n) k o* m k) (pseq_map_cocone_comm m) 0).
Defined.
