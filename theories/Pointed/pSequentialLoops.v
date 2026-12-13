Require Import Basics.Overture Basics.Tactics Basics.Nat
  Basics.PathGroupoids Basics.Equivalences Basics.Contractible.
Require Import Types.Paths Types.Equiv Types.Universe.
Require Import Diagrams.Diagram Diagrams.Sequence Diagrams.Cocone.
Require Import Colimits.Colimit Colimits.Sequential.
Require Import WildCat.Core.
Require Import Pointed.Core Pointed.Loops Pointed.pSequential.

Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Close Scope trunc_scope.
Local Open Scope nat_scope.
Local Open Scope path_scope.
Local Open Scope equiv_scope.

(** * Loops of pointed sequential colimits *)

(** We need the comparison induced by looping the colimit injections, not just an equivalence between the two types.  We first construct a decoder for based paths with variable endpoint, then identify its specialization to loops with [pseq_colimit_loops] on both points and gluing paths. *)

(** ** Decoding based paths *)
Local Definition based_map {X Y : pType} (f : X ->* Y) {x : X}
  (p : point X = x) : point Y = f x
  := (point_eq f)^ @ ap f p.

Local Definition based_triangle {X Y Z : pType}
  (f : X ->* Y) (g : Y ->* Z) (i : X ->* Z) (h : g o* f ==* i)
  {x : X} (p : point X = x)
  : based_map g (based_map f p) @ h x = based_map i p.
Proof.
  destruct p.
  rewrite (dpoint_eq h).
  unfold based_map.
  clear h. pointed_reduce.
  reflexivity.
Defined.

Section Decoder.
  Context (A : pSequence).
  Let S := sequence_psequence A.
  Let C := pSeqColimit A.

  Local Definition based_fib_seq : FibSequence S.
  Proof.
    snapply Build_FibSequence.
    - exact (fun x => point (A x.1) = x.2).
    - intros [n x] p.
      exact (based_map (pseq_map A n) p).
  Defined.

  Local Definition codes (n : nat) (x : A n) : Sequence@{_ Set Set}
    := fib_seq_to_seq based_fib_seq (n;x).

  (** Decode at a later stage by following the gluing paths back to the given endpoint. *)
  Local Definition decode_leg (k : nat)
    : forall n (x : A n), codes n x k -> point C = pseq_inj A n x.
  Proof.
    induction k as [|k ih].
    - exact (fun n x p => based_map (pseq_inj A n) p).
    - intros n x p.
      exact (ih n.+1 (pseq_map A n x) p @ pseq_glue A n x).
  Defined.

  Local Definition decode_comm (k : nat)
    : forall n (x : A n) (p : codes n x k),
      decode_leg k.+1 n x (p^+) = decode_leg k n x p.
  Proof.
    induction k as [|k ih].
    - intros n x p.
      exact (based_triangle _ _ _ (pseq_glue A n) p).
    - intros n x p.
      exact (ap (fun q => q @ pseq_glue A n x)
        (ih n.+1 (pseq_map A n x) p)).
  Defined.

  Local Definition decode (n : nat) (x : A n)
    : Colimit (codes n x) -> point C = pseq_inj A n x.
  Proof.
    snapply Colimit_rec.
    snapply Build_Cocone.
    - exact (fun k => decode_leg k n x).
    - intros k l [] p.
      exact (decode_comm k n x p).
  Defined.

  Local Definition decode_succ n (x : A n)
    : decode n x o colim_succ_seq_to_colim_seq (codes n x)
      == fun y => decode n.+1 (pseq_map A n x) y @ pseq_glue A n x.
  Proof.
    snapply seq_colimit_uniq.
    - reflexivity.
    - intros k p.
      rewrite concat_p1, concat_1p, ap_compose,
        colim_succ_seq_to_colim_seq_beta_glue.
      rewrite (ap_compose (decode n.+1 _) (fun q => q @ pseq_glue A n x)).
      unfold decode.
      rewrite Colimit_rec_beta_colimp.
      napply (@Colimit_rec_beta_colimp _ (codes n x) _ _ k.+1 k.+2 idpath).
  Defined.

  Local Definition transport_decode `{Funext} {Z : Type} (P : Z -> Type)
    {z x y : Z} (p : x = y) (f : P x -> z = x) (g : P y -> z = y)
    (t : P x -> P y) (e : coe (ap P p) = t)
    (h : forall a, g (t a) = f a @ p)
    : transport (fun w => P w -> z = w) p f = g.
  Proof.
    destruct p, e.
    apply path_forall; intro a.
    exact ((h a @ concat_p1 _)^).
  Defined.

  Context `{Univalence}.

  Local Definition decode_family : forall y : C,
    fib_seq_to_type_fam based_fib_seq y -> point C = y.
  Proof.
    snapply Colimit_ind.
    - exact decode.
    - intros n m [] x.
      exact (transport_decode (fib_seq_to_type_fam based_fib_seq)
        (glue S n x) _ _ _ (fib_seq_to_type_fam_beta_glue based_fib_seq n x)
        (decode_succ n x)).
  Defined.

  (** The total space of codes is a sequential colimit of contractible based path spaces.  Since the total space of based paths in the colimit is also contractible, any map over the colimit between them is a fiberwise equivalence. *)
  Local Definition isequiv_decode n (x : A n) : IsEquiv (decode n x).
  Proof.
    refine (@isequiv_from_functor_sigma _ _ _ decode_family _ (pseq_inj A n x)).
    snapply isequiv_contr_contr.
    - srefine (contr_equiv _ (seq_colim_sum_to_sum_seq_colim based_fib_seq)).
      apply contr_colim_contr_seq.
      intro k; exact (contr_basedpaths (point (A k))).
    - apply contr_basedpaths.
  Defined.
End Decoder.

(** ** Comparing loops and based paths *)

(** A based path [p] identifies loops with paths ending at its endpoint.  After applying a pointed map, close the resulting path using the image of [p]. *)
Local Definition close_path {X Y : pType} (i : X ->* Y)
  {x : X} (p : point X = x) (q : point Y = i x) : loops Y
  := q @ (based_map i p)^.

Local Definition extend_comm {X Y : pType} (f : X ->* Y)
  {x : X} (p : point X = x) (l : loops X)
  : based_map f (transport (paths (point X)) p l)
    = transport (paths (point Y)) (based_map f p) (fmap loops f l).
Proof.
  destruct p. unfold based_map.
  pointed_reduce_pmap f.
  exact (whiskerL 1 (concat_p1 _)^).
Defined.

Local Definition close_extend {X Y : pType} (i : X ->* Y)
  {x : X} (p : point X = x) (l : loops X)
  : close_path i p (based_map i (transport (paths (point X)) p l))
    = fmap loops i l.
Proof.
  destruct p. unfold close_path, based_map.
  pointed_reduce_pmap i.
  apply concat_pp_p.
Defined.

Local Definition close_step_aux {Z} {a b c d : Z}
  {u : a = b} {v : a = c} {w : b = c} (t : u @ w = v) (r : d = b)
  : (r @ w) @ v^ = r @ u^.
Proof.
  destruct t, w, u, r. reflexivity.
Defined.

Local Definition close_step {X Y Z : pType}
  (f : X ->* Y) (g : Y ->* Z) (i : X ->* Z) (h : g o* f ==* i)
  {x : X} (p : point X = x) (r : point Z = g (f x))
  : close_path i p (r @ h x) = close_path g (based_map f p) r
  := close_step_aux (based_triangle f g i h p) r.

(** The next square compares the gluing path obtained by decoding with the one used in [pseq_cocone_loops].  For strictly pointed maps and a reflexive triangle we expand [fmap_comp] and [fmap2] on the right.  This lets the endpoint of [l] vary, so the square follows by path induction. *)
Local Definition close_square_strict {X : pType} {Y Z : Type}
  (f : X -> Y) (g : Y -> Z) {x : X} (l : point X = x)
  (F := Build_pMap (A:=X) (B:=[Y, f (point X)]) f 1)
  (G := Build_pMap (A:=[Y, f (point X)]) (B:=[Z, g (f (point X))]) g 1)
  (r := ap (g o f) l) (s := ap f l) (t := ap g (1 @ (s @ 1)))
  : ap (fun q => q @ 1)
      (ap (fun q => q @ 1)
        (ap (fun p => 1 @ ap g p) (whiskerL 1 (concat_p1 s)^)^)
        @ based_triangle F G (G o* F) (reflexivity _) l)
      @ concat_pp_p 1 r 1
    = (close_step_aux (u:=1) (w:=1) 1 (1 @ t) @ concat_pp_p 1 t 1)
      @ ((1 @ concat_pp_p 1 1 (r @ 1) @
          whiskerL 1 (1 @ whiskerL 1
            (whiskerR (ap_compose f g l) 1 @ concat_p_pp (ap g s) 1 1
             @ ((ap_pp g s 1)^ @@ 1))
           @ concat_p_pp 1 (ap g (s @ 1)) 1
           @ ((ap_pp g 1 (s @ 1))^ @@ 1)))^
         @ (concat_1p (r @ 1) @ concat_Ap (f:=g o f) (g:=g o f) (fun _ => 1) l
            @ concat_1p r @ (concat_p1 r)^ @ (concat_1p (r @ 1))^)).
Proof.
  destruct l. reflexivity.
Defined.

Local Definition close_square `{Funext} {X Y Z : pType}
  (f : X ->* Y) (g : Y ->* Z) (i : X ->* Z) (h : g o* f ==* i)
  {x : X} (p : point X = x) (l : loops X)
  : ap (close_path i p)
      (ap (fun q => q @ h x) (ap (based_map g) (extend_comm f p l)^)
       @ based_triangle f g i h (transport (paths (point X)) p l))
      @ close_extend i p l
    = (close_step f g i h p _ @ close_extend g (based_map f p) (fmap loops f l))
      @ ((fmap_comp loops f g)^* @* fmap2 loops h) l.
Proof.
  destruct p. revert i h. napply phomotopy_ind.
  pointed_reduce_pmap f. pointed_reduce_pmap g.
  exact (close_square_strict f g l).
Defined.

(** ** Comparing the two cocones *)

(** [fib_seq_to_seq] advances the starting point recursively.  Keep the stage index in the same normal form, so that both points and gluing paths reduce at a successor. *)
Local Fixpoint stage (k n : nat) : nat
  := match k with
     | O => n
     | S k' => stage k' n.+1
     end.

Local Definition next_stage (k : nat)
  : forall n m, stage k n = m -> stage k.+1 n = m.+1.
Proof.
  induction k as [|k ih].
  - exact (fun n m p => ap S p).
  - exact (fun n => ih n.+1).
Defined.

Local Definition stage_zero (k : nat) : stage k 0 = k.
Proof.
  induction k as [|k ih].
  - reflexivity.
  - exact (next_stage k 0 k ih).
Defined.

Section Compare.
  Context (A : pSequence).
  Let C := pSeqColimit A.
  Let L := pseq_loops A.

  (** At stage [k] the endpoint has advanced [k] steps from [x], while the loop sequence uses the chosen basepoint at stage [m].  Advance [p] along with [x] to compare them. *)
  Local Definition loop_code (k : nat)
    : forall n (x : A n), point (A n) = x ->
      forall m, stage k n = m -> L m <~> codes A n x k.
  Proof.
    induction k as [|k ih].
    - intros n x p m e. destruct e.
      exact (equiv_transport (paths (point (A n))) p).
    - intros n x p.
      exact (ih n.+1 _ (based_map (pseq_map A n) p)).
  Defined.

  Local Definition loop_code_comm (k : nat)
    : forall n (x : A n) (p : point (A n) = x) m (e : stage k n = m) (l : L m),
      (loop_code k n x p m e l)^+
      = loop_code k.+1 n x p m.+1 (next_stage k n m e) (pseq_map L m l).
  Proof.
    induction k as [|k ih].
    - intros n x p m e. destruct e.
      exact (extend_comm (pseq_map A n) p).
    - intros n x p.
      exact (ih n.+1 _ (based_map (pseq_map A n) p)).
  Defined.

  Local Definition close_decode (k : nat)
    : forall n (x : A n) (p : point (A n) = x) m (e : stage k n = m) (l : L m),
      close_path (pseq_inj A n) p (decode_leg A k n x (loop_code k n x p m e l))
      = fmap loops (pseq_inj A m) l.
  Proof.
    induction k as [|k ih].
    - intros n x p m e. destruct e.
      exact (close_extend (pseq_inj A n) p).
    - intros n x p m e l.
      refine (close_step _ _ _ (pseq_glue A n) p _ @ _).
      exact (ih n.+1 _ (based_map (pseq_map A n) p) m e l).
  Defined.

  Local Definition close_decode_step {U V W T : Type}
    (d : U -> V) (g : V -> W) (f : W -> T) (b : V -> T)
    (h : f o g == b) {u u' : U} (r : u = u') {v : V} (s : d u' = v)
    {y z : T} (a : b v = y) (a' : b (d u) = z) (t : z = y)
    (q : ap b (ap d r @ s) @ a = a' @ t)
    : ap f (ap (g o d) r @ ap g s) @ (h v @ a)
      = (h (d u) @ a') @ t.
  Proof.
    destruct r, s, a, a'.
    cbn in q. rewrite concat_1p in q.
    destruct q. cbn. by rewrite concat_1p, !concat_p1.
  Defined.

  Local Definition close_decode_comm `{Funext} (k : nat)
    : forall n (x : A n) (p : point (A n) = x) m (e : stage k n = m) (l : L m),
      ap (close_path (pseq_inj A n) p)
        (ap (decode_leg A k.+1 n x) (loop_code_comm k n x p m e l)^
         @ decode_comm A k n x (loop_code k n x p m e l))
        @ close_decode k n x p m e l
      = close_decode k.+1 n x p m.+1 (next_stage k n m e) (pseq_map L m l)
        @ legs_comm (pseq_cocone_loops A) m m.+1 idpath l.
  Proof.
    induction k as [|k ih].
    - intros n x p m e l. destruct e.
      lhs napply (whiskerR (ap (ap (close_path (pseq_inj A n) p))
        (whiskerR (ap_compose (based_map (pseq_inj A n.+1))
          (fun q => q @ pseq_glue A n x) (extend_comm (pseq_map A n) p l)^) _)) _).
      exact (close_square _ _ _ (pseq_glue A n) p l).
    - intros n x p m e l.
      exact (close_decode_step _ (fun q => q @ pseq_glue A n x) _ _
        (close_step _ _ _ (pseq_glue A n) p) _ _ _ _ _
        (ih n.+1 _ (based_map (pseq_map A n) p) m e l)).
  Defined.

  Let D := codes A 0 (point (A 0)).
  Let E := sequence_psequence L.

  Local Definition loop_code_equiv : E ~d~ D.
  Proof.
    snapply Build_diagram_equiv.
    - snapply Build_DiagramMap.
      + exact (fun k => loop_code k 0 _ 1 k (stage_zero k)).
      + intros k m [] l.
        exact (loop_code_comm k 0 _ 1 k (stage_zero k) l).
    - intro k.
      exact (equiv_isequiv (loop_code k 0 _ 1 k (stage_zero k))).
  Defined.

  Local Definition loop_decode : pSeqColimit L -> loops C
    := close_path (pseq_inj A 0) 1 o decode A 0 (point (A 0))
       o functor_Colimit loop_code_equiv.

  Local Definition loop_decode_cmp `{Funext}
    : loop_decode == pseq_colimit_loops A.
  Proof.
    snapply seq_colimit_uniq.
    - exact (fun k => close_decode k 0 _ 1 k (stage_zero k)).
    - intros k l.
      unfold loop_decode.
      rewrite (ap_compose (decode A 0 _ o functor_Colimit loop_code_equiv)
        (close_path (pseq_inj A 0) 1)),
        (ap_compose (functor_Colimit loop_code_equiv) (decode A 0 _)).
      unfold functor_Colimit, functor_Colimit_half.
      rewrite Colimit_rec_beta_colimp.
      change (legs_comm _ k k.+1 _ l) with (ap (inj D k.+1)
        (loop_code_comm k 0 _ 1 k (stage_zero k) l)^
          @ glue D k (loop_code k 0 _ 1 k (stage_zero k) l)).
      rewrite ap_pp, <- (ap_compose (inj D k.+1) (decode A 0 _)).
      unfold decode.
      rewrite (@Colimit_rec_beta_colimp _ D _ _ k k.+1 idpath).
      unfold pseq_colimit_loops, pseq_colimit_rec.
      cbn beta iota zeta delta [pointed_fun].
      rewrite (@Colimit_rec_beta_colimp _ E _ _ k k.+1 idpath).
      exact (close_decode_comm k 0 _ 1 k (stage_zero k) l).
  Defined.
End Compare.

(** ** The canonical comparison is an equivalence *)

(** Use the universe of the stages for both colimits, and a single larger universe for [pType] and the family of codes. *)
Local Unset Universe Minimization ToSet.

Instance isequiv_pseq_colimit_loops@{u v | u < v} `{Univalence}
  (A : pSequence@{u}) : IsEquiv (pseq_colimit_loops@{u v} A).
Proof.
  refine (isequiv_homotopic (loop_decode A) (loop_decode_cmp@{u v v u} A)).
  unfold loop_decode.
  snapply isequiv_compose.
  - snapply isequiv_compose.
    + exact (isequiv_functor_colimit (loop_code_equiv A)
        (iscolimit_colimit _) (iscolimit_colimit _)).
    + exact (isequiv_decode@{u v v u u v u u} A 0 (point (A 0))).
  - exact (isequiv_concat_r _ _).
Defined.

Definition pequiv_pseq_colimit_loops@{u v | u < v} `{Univalence}
  (A : pSequence@{u})
  : pSeqColimit (pseq_loops@{u v} A) <~>* loops (pSeqColimit A)
  := Build_pEquiv (pseq_colimit_loops A) _.
