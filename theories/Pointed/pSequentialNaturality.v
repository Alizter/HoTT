Require Import Basics.Overture Basics.Tactics Basics.Nat Basics.Equivalences
  Basics.Contractible Basics.PathGroupoids.
Require Import Types.Paths Types.Sigma Types.Equiv.
Require Import Colimits.Colimit Colimits.Sequential.
Require Import WildCat.Core WildCat.Square.
Require Import Pointed.Core Pointed.Loops Pointed.pSequential Pointed.pSequentialMaps.

Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Open Scope nat_scope.
Local Open Scope equiv_scope.
Local Open Scope path_scope.

(** * Naturality of the comparison from the colimit of loops to the loops of the colimit *)

(** ** Uniqueness of the pointed structure on a cocone *)

(** If the next stage together with its compatibility witness is contractible, agreement at zero extends stage by stage.  We keep the resulting paths and their coherence pointwise, rather than using function extensionality to identify the sequences. *)
Section Unique.
  Context {P : nat -> Type} (R : forall n, P n -> P n.+1 -> Type)
    (c : forall n x, Contr (sig (R n x)))
    (f g : forall n, P n) (r : forall n, R n (f n) (f n.+1))
    (s : forall n, R n (g n) (g n.+1)) (p : f 0 = g 0).

  Local Definition extend_path (n : nat) (q : f n = g n)
    : {t : f n.+1 = g n.+1 &
        transport (R n (g n)) t (transport (fun x => R n x (f n.+1)) q (r n)) = s n}.
  Proof.
    apply (equiv_path_sigma (R n (g n)) (f n.+1; _) (g n.+1; s n))^-1.
    apply path_contr.
  Defined.

  Local Fixpoint stage_path (n : nat) : f n = g n :=
    match n with
    | O => p
    | S m => (extend_path m (stage_path m)).1
    end.
End Unique.

(** Loop the legs and the pointed triangle witnesses before applying the recursor. *)
Local Definition loop_triangle@{u v | u < v} {A B X : pType@{u}} (a : A ->* B)
  (j : B ->* X) {i : A ->* X} (p : j o* a ==* i)
  : fmap@{v v u u} loops j o* fmap loops a ==* fmap loops i
  := (fmap_comp loops a j)^* @* fmap2 loops p.

Local Definition loop_rec@{i j u v | i <= u, j <= u, u < v}
  {A : pSequence@{i}} {X : pType@{j}}
  (f : forall n, A n ->* X) (h : forall n, f n.+1 o* pseq_map A n ==* f n)
  : pSeqColimit (pseq_loops@{i v} A) ->* loops X
  := pseq_colimit_rec (pseq_cocone_of_pmaps (A:=pseq_loops@{i v} A)
       (fun n => fmap@{v v u u} loops (f n))
       (fun n => loop_triangle@{u v} (pseq_map A n) (f n.+1) (h n))).

Local Abbreviation L f := (fmap loops f : loops _ ->* loops _).
Local Definition L2 {A B : pType} {f g : A ->* B} (p : f ==* g)
  : L f ==* L g := fmap2 loops p.

(** The action of a homotopy on paths with independently varying endpoints. *)
Local Definition ap_endpoints_homotopy {A B : Type} {f g : A -> B}
  (p : f == g) {x y : A} {u v : B} {r : f x = u} {s : f y = v}
  {t : g x = u} {w : g y = v} (e : p x = r @ t^) (d : p y = s @ w^) (l : x = y)
  : Loops.ap_endpoints f r s l = Loops.ap_endpoints g t w l.
Proof.
  destruct t, w. apply moveR_pM in e, d. destruct e, d.
  refine (_ @ (concat_p1 _)^ @ (concat_1p _)^).
  apply moveR_Vp. apply (concat_Ap (fun x => p x @ 1)).
Defined.

Local Definition loop_homotopy {A B : pType} {f g : A ->* B}
  (p : f ==* g) (l : loops A)
  : L2 p l = ap_endpoints_homotopy (f:=f) (g:=g) p (dpoint_eq p) (dpoint_eq p) l.
Proof.
  pointed_strictify g. destruct f as [f r], p as [p e], A as [A x].
  cbn in *. unfold point in *. generalize (concat_p1 (p x) @ e @ concat_p1 r).
  clear e. intros []. reflexivity.
Defined.

Local Definition compare_endpoints {A B : Type} {f g : A -> B}
  (h k : f == g) (d : h == k) {x y : A} {u v : B} {r : f x = u} {s : f y = v}
  {t : g x = u} {w : g y = v} (e : k x = r @ t^) (e' : k y = s @ w^) (l : x = y)
  : ap_endpoints_homotopy h (d x @ e) (d y @ e') l = ap_endpoints_homotopy k e e' l.
Proof.
  destruct l, t, w. unfold ap_endpoints_homotopy. cbn.
  revert e e'. generalize (d x). generalize (k x). intros ? [] e e'.
  rewrite (concat_1p e), (concat_1p e'). reflexivity.
Defined.

Local Definition compare_loop_homotopies {A X : pType} {f g : A ->* X}
  (h k : f ==* g) (d : forall x, h x = k x)
  (e : dpoint_eq h = d pt @ dpoint_eq k) (l : loops A)
  : L2 h l = L2 k l.
Proof.
  rewrite !loop_homotopy, e.
  exact (compare_endpoints (f:=f) (g:=g) h k d (dpoint_eq k) (dpoint_eq k) l).
Defined.

Section Pointings.
  Universe i u.
  Context {A : pSequence@{i}} {X : pType@{u}} (f : forall n, A n -> X).

  Local Definition leg_base (n : nat) := f n (point (A n)) = point X.
  Local Definition pointed_leg (n : nat) (p : leg_base n) : A n ->* X
    := Build_pMap (f n) p.

  Local Definition triangle_base (n : nat)
    (t : f n.+1 (pseq_map A n pt) = f n pt) (a : leg_base n) (b : leg_base n.+1)
    := t = (ap (f n.+1) (point_eq (pseq_map A n)) @ b) @ a^.

  Universe v.
  Constraint i <= u, u < v.

  Local Definition compare_legs (n : nat) {p q : leg_base n} (e : p = q)
    : fmap@{v v u u} loops (pointed_leg n p) ==* fmap loops (pointed_leg n q).
  Proof.
    destruct e. reflexivity.
  Defined.

  Local Definition compare_triangles (n : nat)
    {a a' : leg_base n} {b b' : leg_base n.+1} (e : a = a') (e' : b = b')
    (h : pointed_leg n.+1 b o* pseq_map A n ==* pointed_leg n a)
    (k : pointed_leg n.+1 b' o* pseq_map A n ==* pointed_leg n a')
    (d : forall x, h x = k x)
    (c : transport (triangle_base n (h pt) a') e'
      (transport (fun x => triangle_base n (h pt) x b) e (dpoint_eq h))
      = d pt @ dpoint_eq k) (l : loops@{i} (A n))
    : loop_triangle@{u v} (pseq_map A n) (pointed_leg n.+1 b) h l
        @ compare_legs n e l
      = compare_legs n.+1 e' (fmap@{v v i i} loops (pseq_map A n) l)
        @ loop_triangle@{u v} (pseq_map A n) (pointed_leg n.+1 b') k l.
  Proof.
    destruct e, e'.
    lhs napply concat_p1. rhs napply concat_1p.
    exact (whiskerL _ (compare_loop_homotopies h k d c l)).
  Defined.

  (** Compare the two successor pointings using [h n], adjusting the witness for [k n] by [d n pt].  The second component of [extend_path] then supplies the coherence for [compare_triangles]. *)
  Local Definition compare_pointings (p q : forall n, leg_base n)
    (h : forall n, pointed_leg n.+1 (p n.+1) o* pseq_map A n ==* pointed_leg n (p n))
    (k : forall n, pointed_leg n.+1 (q n.+1) o* pseq_map A n ==* pointed_leg n (q n))
    (e : p 0 = q 0) (d : forall n x, h n x = k n x)
    : loop_rec@{i u u v} (fun n => pointed_leg n (p n)) h
      ==* loop_rec@{i u u v} (fun n => pointed_leg n (q n)) k.
  Proof.
    pose (R := fun n => triangle_base n (h n pt)).
    pose (r := fun n => dpoint_eq (h n)).
    pose (s := fun n => d n pt @ dpoint_eq (k n)).
    assert (forall n a, Contr (sig (R n a))) as c.
    { intros n a.
      pose (b := equiv_concat_lr (ap (f n.+1) (point_eq (pseq_map A n))) a^).
      refine (contr_equiv' {x : leg_base n.+1 & b x = h n pt} _).
      - apply equiv_functor_sigma_id. intro x. apply equiv_path_inverse.
      - exact (contr_map_isequiv b (h n pt)). }
    pose (w := stage_path R c p q r s e).
    snapply Build_pHomotopy.
    - snapply seq_colimit_uniq@{i i i u i Set Set}.
      + exact (fun n => compare_legs n (w n)).
      + intros n l.
        lhs napply (whiskerR@{u}
          (Colimit_rec_beta_colimp@{u i i i i Set Set} _ _ n n.+1 1 l) _).
        rhs napply (whiskerL@{u} _
          (Colimit_rec_beta_colimp@{u i i i i Set Set} _ _ n n.+1 1 l)).
        exact (compare_triangles n (w n) (w n.+1) (h n) (k n) (d n)
          (extend_path R c p q r s n (w n)).2 l).
    - pose proof (dpoint_eq (compare_legs 0 e)) as b.
      cbv delta [dpoint_eq point_eq ap] in b |- *. exact b.
  Defined.
End Pointings.

(** ** Looping triangles *)

Local Definition Cmp@{u v | u < v} {A B C : pType@{u}} (f : A ->* B) (g : B ->* C)
  : L (g o* f) ==* L g o* L f := fmap_comp@{v v u u u u} loops f g.

Local Definition loop_triangle_compute {A B X : pType} (a : A ->* B) (j : B ->* X)
  {i : A ->* X} (p : j o* a ==* i) (l : loops A)
  : loop_triangle a j p l = (Cmp a j l)^ @ L2 p l := 1.

(** The [endpoint_] lemmas compute the pointedness witnesses of the corresponding operations in [Pointed.Core] at a single endpoint.  We use them twice, so that we can induct on [l] before eliminating the two witnesses.  Only the values of the homotopies at the common endpoint then remain. *)
Local Definition endpoint_pp {X : Type} {a b c d : X} {r : a = d} {s : b = d}
  {t : c = d} {p : a = b} {q : b = c} (e : p = r @ s^) (k : q = s @ t^)
  : p @ q = r @ t^
  := e @@ k @ concat_pp_p _ _ _ @ whiskerL _ (concat_V_pp _ _).

Local Definition ap_endpoints_pp {A X : Type} {f g h : A -> X}
  (p : f == g) (q : g == h) {x y : A} (l : x = y)
  {r : f x = h x} {s : f y = h y} {t : g x = h x} {w : g y = h y}
  (e : p x = r @ t^) (d : p y = s @ w^) (k : q x = t @ 1^) (m : q y = w @ 1^)
  : ap_endpoints_homotopy (f:=f) (g:=h) (fun z => p z @ q z)
      (endpoint_pp e k) (endpoint_pp d m) l
    = ap_endpoints_homotopy p e d l @ ap_endpoints_homotopy q k m l.
Proof.
  destruct l.
  revert r e. snapply (equiv_path_ind (fun r => equiv_moveL_pV t (p x) r)).
  revert s d. snapply (equiv_path_ind (fun s => equiv_moveL_pV w (p x) s)).
  revert t k. snapply (equiv_path_ind (fun t => equiv_moveL_pV 1 (q x) t)).
  revert w m. snapply (equiv_path_ind (fun w => equiv_moveL_pV 1 (q x) w)).
  unfold ap_endpoints_homotopy, Loops.ap_endpoints. cbn.
  generalize (p x) (q x). generalize (h x) (g x).
  intros ? ? [] []. reflexivity.
Defined.

Local Definition loop_pp {A X : pType} {f g h : A ->* X}
  (p : f ==* g) (q : g ==* h) (l : loops A)
  : L2 (p @* q) l = L2 p l @ L2 q l.
Proof.
  rewrite !loop_homotopy. pointed_strictify h.
  exact (ap_endpoints_pp (f:=f) (g:=g) (h:=h) p q l
    (dpoint_eq p) (dpoint_eq p) (dpoint_eq q) (dpoint_eq q)).
Defined.

Local Definition endpoint_V {X : Type} {a b c : X} {r : a = c} {t : b = c}
  {p : a = b} (e : p = r @ t^)
  : p^ = t @ r^.
Proof.
  revert p e. napply paths_ind_r. revert a r. napply paths_ind_r.
  revert b t. napply paths_ind_r. reflexivity.
Defined.

Local Definition ap_endpoints_V {A X : Type} {f g : A -> X} (p : f == g)
  {x y : A} (l : x = y) {r : f x = g x} {s : f y = g y}
  (e : p x = r @ 1^) (d : p y = s @ 1^)
  : ap_endpoints_homotopy (f:=g) (g:=f) (fun z => (p z)^)
      (endpoint_V e) (endpoint_V d) l
    = (ap_endpoints_homotopy p e d l)^.
Proof.
  destruct l.
  revert r e. snapply (equiv_path_ind (fun r => equiv_moveL_pV 1 (p x) r)).
  revert s d. snapply (equiv_path_ind (fun s => equiv_moveL_pV 1 (p x) s)).
  unfold ap_endpoints_homotopy, Loops.ap_endpoints. cbn.
  generalize (p x). generalize (g x). intros ? []. reflexivity.
Defined.

Local Definition loop_V {A X : pType} {f g : A ->* X}
  (p : f ==* g) (l : loops A)
  : L2 p^* l = (L2 p l)^.
Proof.
  rewrite !loop_homotopy. pointed_strictify g.
  exact (ap_endpoints_V (f:=f) (g:=g) p l (dpoint_eq p) (dpoint_eq p)).
Defined.

Local Definition triangle_pp {A B X : pType} (a : A ->* B) (j : B ->* X)
  {i i' : A ->* X} (p : j o* a ==* i) (q : i ==* i') (l : loops A)
  : loop_triangle a j (p @* q) l = loop_triangle a j p l @ L2 q l.
Proof.
  exact (whiskerL (Cmp a j l)^ (loop_pp p q l) @ concat_p_pp _ _ _).
Defined.

Local Definition endpoint_post {X Y : Type} (g : X -> Y)
  {a b c : X} {r : a = c} {t : b = c} {p : a = b} (e : p = r @ t^)
  : ap g p = (ap g r @ 1) @ (ap g t @ 1)^.
Proof.
  revert p e. napply paths_ind_r. revert a r. napply paths_ind_r.
  revert b t. napply paths_ind_r. reflexivity.
Defined.

Local Definition equiv_endpoint {X : Type} {a b : X} (p : a = b) (r : b = a)
  : (p^ = r) <~> (p = 1 @ r^)
  := equiv_concat_lr (inv_V p)^ (concat_1p r^)^ oE equiv_ap inverse p^ r.

Local Definition post_triangle_aux {A B X Y : Type}
  (a : A -> B) (j : B -> X) {i : A -> X} (p : j o a == i) (g : X -> Y)
  {x y : A} (l : x = y) {r : i x = j (a x)} {s : i y = j (a y)}
  (e : p x = 1 @ r^) (d : p y = 1 @ s^)
  : ((Loops.ap_endpoints_comp a (g o j) 1 1 1 1 l)^
      @ ap_endpoints_homotopy (f:=g o j o a) (g:=g o i)
          (fun z => 1 @ ap g (p z))
          (endpoint_pp (r:=1) 1 (endpoint_post g e))
          (endpoint_pp (r:=1) 1 (endpoint_post g d)) l)
      @ Loops.ap_endpoints_comp i g r s 1 1 l
    = Loops.ap_endpoints_comp j g 1 1 1 1 (Loops.ap_endpoints a 1 1 l)
      @ ap (Loops.ap_endpoints g 1 1)
        ((Loops.ap_endpoints_comp a j 1 1 1 1 l)^ @ ap_endpoints_homotopy p e d l).
Proof.
  destruct l.
  revert r e. snapply (equiv_path_ind (equiv_endpoint (p x))).
  revert s d. snapply (equiv_path_ind (equiv_endpoint (p x))).
  unfold ap_endpoints_homotopy, Loops.ap_endpoints, Loops.ap_endpoints_comp. cbn.
  generalize (p x). generalize (i x). intros ? []. reflexivity.
Defined.

Local Definition post_triangle@{u v | u < v} {A B X Y : pType@{u}}
  (a : A ->* B) (j : B ->* X) {i : A ->* X} (p : j o* a ==* i) (g : X ->* Y)
  (l : loops A)
  : loop_triangle@{u v} a (g o* j) (pmap_compose_assoc g j a @* pmap_postwhisker g p) l
      @ Cmp i g l
    = Cmp j g (L a l) @ ap (L g) (loop_triangle a j p l).
Proof.
  rewrite !loop_triangle_compute, !loop_homotopy.
  pointed_strictify a. pointed_strictify j. pointed_strictify g.
  exact (post_triangle_aux a j (i:=i) p g l (dpoint_eq p) (dpoint_eq p)).
Defined.

Local Definition endpoint_pre {X : Type} {a b c : X}
  {r : a = c} {t : b = c} {p : a = b} (e : p = r @ t^)
  : p = (1 @ r) @ (1 @ t)^.
Proof.
  revert p e. napply paths_ind_r. revert a r. napply paths_ind_r.
  revert b t. napply paths_ind_r. reflexivity.
Defined.

Local Definition pre_triangle_aux {A B X Y : Type}
  (f : A -> B) (b : B -> X) (j : X -> Y) {i : B -> Y} (q : j o b == i)
  {x y : A} (l : x = y) {r : i (f x) = j (b (f x))} {s : i (f y) = j (b (f y))}
  (e : q (f x) = 1 @ r^) (d : q (f y) = 1 @ s^)
  : ap_endpoints_homotopy (f:=j o b o f) (g:=j o b o f)
      (r:=1) (s:=1) (t:=1) (w:=1) (fun _ => 1) 1 1 l
      @ ap_endpoints_homotopy (f:=j o b o f) (g:=i o f)
          (fun z => q (f z)) (endpoint_pre e) (endpoint_pre d) l
      @ Loops.ap_endpoints_comp f i 1 1 r s l
    = Loops.ap_endpoints_comp (b o f) j 1 1 1 1 l
      @ (ap (Loops.ap_endpoints j 1 1) (Loops.ap_endpoints_comp f b 1 1 1 1 l)
        @ ((Loops.ap_endpoints_comp b j 1 1 1 1 (Loops.ap_endpoints f 1 1 l))^
          @ ap_endpoints_homotopy q e d (Loops.ap_endpoints f 1 1 l))).
Proof.
  destruct l.
  revert r e. snapply (equiv_path_ind (equiv_endpoint (q (f x)))).
  revert s d. snapply (equiv_path_ind (equiv_endpoint (q (f x)))).
  unfold ap_endpoints_homotopy, Loops.ap_endpoints, Loops.ap_endpoints_comp. cbn.
  generalize (q (f x)). generalize (i (f x)). intros ? []. reflexivity.
Defined.

Local Definition pre_triangle {A B X Y : pType}
  (f : A ->* B) (b : B ->* X) (j : X ->* Y) {i : B ->* Y} (q : j o* b ==* i)
  (l : loops A)
  : L2 (pmap_compose_assoc j b f)^* l @ L2 (pmap_prewhisker f q) l @ Cmp f i l
    = Cmp (b o* f) j l @ (ap (L j) (Cmp f b l) @ loop_triangle b j q (L f l)).
Proof.
  rewrite loop_triangle_compute, !loop_homotopy.
  pointed_strictify f. pointed_strictify b. pointed_strictify j.
  exact (pre_triangle_aux f b j (i:=i) q l (dpoint_eq q) (dpoint_eq q)).
Defined.

(** Paste a transition square [s] with a cocone triangle [q].  We form this composite in the common universe of the loop functor: in particular the pointed witness in [s^*] must be computed there, even when the target sequence is smaller. *)
Local Definition paste_triangle@{u |} {A B X Y Z : pType@{u}}
  {a : A ->* B} {b : X ->* Y} {f : A ->* X} {g : B ->* Y}
  (s : b o* f ==* g o* a) {j : Y ->* Z} {i : X ->* Z} (q : j o* b ==* i)
  : (j o* g) o* a ==* i o* f
  := pmap_compose_assoc j g a @* pmap_postwhisker j s^*
       @* (pmap_compose_assoc j b f)^* @* pmap_prewhisker f q.

(** Looping the pasted triangle agrees with first looping the square and the triangle separately, up to the composition comparisons on the two legs. *)
Local Definition pre_square@{u v | u < v} {A B X Y Z : pType@{u}}
  (a : A ->* B) (b : X ->* Y) (f : A ->* X) (g : B ->* Y)
  (s : b o* f ==* g o* a) (j : Y ->* Z) {i : X ->* Z} (q : j o* b ==* i)
  (l : loops A)
  : loop_triangle@{u v} a (j o* g) (paste_triangle s q) l @ Cmp f i l
    = Cmp g j (L a l) @ (ap (L j) ((Cmp f b l)^ @ L2 s l @ Cmp a g l)^
      @ loop_triangle b j q (L f l)).
Proof.
  unfold paste_triangle. rewrite 2 triangle_pp.
  lhs napply concat_pp_p. lhs napply concat_pp_p.
  rewrite (concat_p_pp (L2 _ l) _ (Cmp f i l)), pre_triangle.
  lhs napply concat_p_pp. rewrite (post_triangle a g s^* j l).
  lhs napply concat_pp_p. apply whiskerL.
  lhs napply concat_p_pp. apply whiskerR.
  refine ((ap_pp (L j) (loop_triangle a g s^* l) (Cmp f b l))^ @ _). apply ap.
  rhs napply inv_pp. rhs napply (whiskerL _ (inv_Vp _ _)).
  rhs napply concat_p_pp.
  exact (whiskerR (whiskerL _ (loop_V s l)) _).
Defined.

(** ** The two induced cocones *)

Local Definition post_comm {A : pSequence} {X : pType} (g : pSeqColimit A ->* X) (n : nat)
  : (g o* pseq_inj A n.+1) o* pseq_map A n ==* g o* pseq_inj A n
  := pmap_compose_assoc _ _ _ @* pmap_postwhisker g (pseq_glue A n).

Local Definition post_loops@{i j u v | i <= u, j <= u, u < v}
  {A : pSequence@{i}} {X : pType@{j}} (g : pSeqColimit A ->* X)
  : loop_rec@{i j u v} (fun n => g o* pseq_inj A n) (post_comm g)
    ==* fmap@{v v u u} loops g o* pseq_colimit_loops@{i v} A.
Proof.
  snapply Build_pHomotopy.
  - snapply seq_colimit_uniq.
    + exact (fun n => Cmp@{u v} (pseq_inj A n) g).
    + intros n l.
      lhs napply (whiskerR@{u} (Colimit_rec_beta_colimp@{u i i i i Set Set} _ _ n n.+1 1 l) _).
      refine (post_triangle@{u v} (pseq_map A n) (pseq_inj A n.+1) (pseq_glue A n) g l @ _).
      apply whiskerL.
      refine (_ @ (ap_compose@{i u u} (pseq_colimit_loops A)
        (fmap@{v v u u} loops g : loops (pSeqColimit A) ->* loops X)
        (pseq_glue (pseq_loops A) n l))^).
      pose proof (ap (ap (fmap@{v v u u} loops g : loops (pSeqColimit A) ->* loops X))
        (Colimit_rec_beta_colimp _ (pseq_cocone_loops A) n n.+1 1 l)^) as beta.
      cbv delta [ap loop_triangle] in beta |- *. exact beta.
  - pose proof (dpoint_eq (Cmp@{u v} (pseq_inj A 0) g)) as b.
    cbv delta [dpoint_eq point_eq ap] in b |- *. exact b.
Defined.

Local Definition pre_loops@{i j u v | i <= u, j <= u, u < v}
  {A : pSequence@{i}} {B : pSequence@{j}} (f : pSequenceMap A B)
  : pHomotopy@{u u}
      (loop_rec@{i u u v} (fun n => pmap_compose@{u u u} (pseq_inj B n) (f n))
        (fun n => paste_triangle@{u} (pseq_map_comm f n) (pseq_glue B n)))
      (pmap_compose@{u u u} (pseq_colimit_loops@{j v} B)
        (functor_pseq_colimit (pseq_loops_map@{i j u v} f))).
Proof.
  snapply Build_pHomotopy.
  - snapply seq_colimit_uniq@{i i i u i Set Set}.
    + exact (fun n => Cmp@{u v} (f n) (pseq_inj B n)).
    + intros n l.
      lhs napply (whiskerR@{u} (Colimit_rec_beta_colimp@{u i i i i Set Set} _ _ n n.+1 1 l) _).
      refine (pre_square@{u v} (pseq_map A n) (pseq_map B n) (f n) (f n.+1)
        (pseq_map_comm f n) (pseq_inj B n.+1) (pseq_glue B n) l @ _).
      apply whiskerL.
      pose (m := pseq_loops_map@{i j u v} f).
      rhs napply (ap_compose (functor_pseq_colimit m) (pseq_colimit_loops B)
        (pseq_glue (pseq_loops A) n l)).
      rhs napply (ap _ (functor_pseq_colimit_glue m n l)).
      rhs napply ap_pp.
      apply concat2.
      * exact (ap_compose (pseq_inj (pseq_loops B) n.+1) (pseq_colimit_loops B)
          (pseq_map_comm m n l)^).
      * symmetry.
        exact (Colimit_rec_beta_colimp _ (pseq_cocone_loops B) n n.+1 1 (m n l)).
  - refine (dpoint_eq (Cmp@{u v} (f 0) (pseq_inj B 0)) @ _).
    apply whiskerL, ap, whiskerR.
    refine (ap_compose (pseq_inj (pseq_loops B) 0) (pseq_colimit_loops B)
      (point_eq (fmap@{v v u u} loops (f 0) : loops (A 0) ->* loops (B 0))) @ _).
    apply ap. symmetry. apply concat_p1.
Defined.

(** The two composites come from looping cocones with the same underlying legs.  Their pointings agree at stage zero, so [compare_pointings] reduces the comparison to the computation rule on gluing paths. *)
Definition pseq_colimit_loops_natural@{i j u v | i <= u, j <= u, u < v}
  {A : pSequence@{i}} {B : pSequence@{j}} (f : pSequenceMap A B)
  : pHomotopy@{u u}
      (pmap_compose@{u u u} (pseq_colimit_loops@{j v} B)
        (functor_pseq_colimit (pseq_loops_map@{i j u v} f)))
      (pmap_compose@{u u u} (fmap@{v v u u} loops (functor_pseq_colimit f))
        (pseq_colimit_loops@{i v} A)).
Proof.
  refine ((pre_loops@{i j u v} f)^* @* _
    @* post_loops@{i u u v} (functor_pseq_colimit f)).
  refine (compare_pointings@{i u v} (A:=A) (X:=pSeqColimit B)
    (fun n => pseq_inj B n o f n)
    (fun n => point_eq (pmap_compose@{u u u} (pseq_inj B n) (f n)))
    (fun n => point_eq (pmap_compose@{i u i} (functor_pseq_colimit f) (pseq_inj A n)))
    (fun n => paste_triangle@{u} (pseq_map_comm f n) (pseq_glue B n))
    (post_comm@{u i} (functor_pseq_colimit f)) _ _).
  - symmetry. apply concat_1p.
  - intros n x.
    lhs napply (whiskerR (concat_p1 _ @ concat_1p _) _).
    rhs napply concat_1p.
    exact (functor_pseq_colimit_glue f n x)^.
Defined.
