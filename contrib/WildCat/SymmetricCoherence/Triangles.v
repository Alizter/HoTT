From HoTT Require Import Basics Types.Equiv Types.Sigma HFiber.
From HoTT.WildCat Require Import Core Equiv Universe.

(** * Strict reversal by storing both triangles *)

(** An ordinary equivalence contains one triangle identity. Instead of deriving the other triangle each time we invert, store it too. The two directions share the maps and homotopies, so reversal just exchanges the roles of the two triangles. *)
Definition OtherTriangle {A B : Type} (e : A <~> B)
  := forall b, eissect e (e^-1 b) = ap e^-1 (eisretr e b).

Definition TwoTriangles (A B : Type)
  := {e : A <~> B & OtherTriangle e}.

Definition backward {A B} (x : TwoTriangles A B) : B <~> A
  := Build_Equiv B A (x.1^-1)
       (Build_IsEquiv B A _ x.1 (eissect x.1) (eisretr x.1) x.2).

Definition swap {A B} (x : TwoTriangles A B) : TwoTriangles B A
  := (backward x; eisadj x.1).

Definition add_triangle {A B} (e : A <~> B) : TwoTriangles A B
  := (e; eisadj (equiv_inverse e)).

Definition identity (A : Type) : TwoTriangles A A
  := (equiv_idmap A; fun _ => 1).

(** Compose the backward equivalences in reverse order to get the second triangle by the same recipe as the first. *)
Definition compose_triangles {A B C} (y : TwoTriangles B C)
  (x : TwoTriangles A B) : TwoTriangles A C
  := (equiv_compose' y.1 x.1;
      eisadj (equiv_compose' (backward x) (backward y))).

Section Conversion.
  Context {A B C : Type} (x : TwoTriangles A B) (y : TwoTriangles B C).

  Definition swap_swap : swap (swap x) = x := idpath.
  Definition swap_identity : swap (identity A) = identity A := idpath.
  Definition swap_compose
    : swap (compose_triangles y x) = compose_triangles (swap x) (swap y)
    := idpath.

  Definition equiv_swap : TwoTriangles A B <~> TwoTriangles B A
    := Build_Equiv _ _ swap (Build_IsEquiv _ _ swap swap
         (fun _ => 1) (fun _ => 1) (fun _ => 1)).

  (** [Fail] tests conversion with [idpath], not inequality. Forgetting after adding a triangle computes, but rebuilding uses a derived triangle rather than the stored one. Nor does composition have a strict left unit. *)
  Definition forget_add : (add_triangle x.1).1 = x.1 := idpath.
  Fail Definition add_forget : add_triangle x.1 = x := idpath.
  Fail Definition forget_swap : (swap x).1 = equiv_inverse x.1 := idpath.
  Fail Definition left_unit : compose_triangles (identity B) x = x := idpath.
End Conversion.

(** ** What does forgetting the extra triangle lose? *)

(** The projection is an equivalence precisely when each fiber is contractible. The fibers are inhabited by construction, but even over the identity the extra choice is a family of 2-loops. *)
Definition fiber_forget {A B} (e : A <~> B)
  : hfiber (@pr1 _ (@OtherTriangle A B)) e <~> OtherTriangle e
  := equiv_inverse (hfiber_fibration e _).

Definition other_triangle_identity (A : Type)
  : OtherTriangle (equiv_idmap A) = (forall x : A, (1 : x = x) = 1)
  := idpath.

(** With function extensionality and a 1-truncated source, the extra triangle is a proposition. This is a sufficient condition, not a claim that 1-truncation is necessary. *)
Section Comparison.
  Context `{Funext} {A B : Type} `{IsTrunc 1 A}.

  Definition equiv_forget : TwoTriangles A B <~> (A $<~> B).
  Proof.
    refine (equiv_adjointify pr1 add_triangle (fun _ => 1) _).
    intro x. apply path_sigma_hprop. reflexivity.
  Defined.

  (** The projection to functions then satisfies the path-space hypothesis of [hasmorext_core] for this pair of objects. *)
  Definition isequiv_ap_forget (x y : TwoTriangles A B)
    : IsEquiv (ap (x:=x) (y:=y) (fun z : TwoTriangles A B => equiv_fun z.1)).
  Proof.
    snapply isequiv_homotopic.
    - exact (ap equiv_fun o ap (x:=x) (y:=y) equiv_forget).
    - exact _.
    - intro p. destruct p. reflexivity.
  Defined.
End Comparison.

(** ** Why replacing [HasEquivs] alone does not give strict reversal *)

(** Keep this alternative structure explicit so it does not replace the ordinary equivalences of types elsewhere. [cate_inv] asks for the inverse map and rebuilds the equivalence by adjointification; it never asks for the stored reverse equivalence. *)
Definition hasequivs_triangles : HasEquivs Type.
Proof.
  snapply Build_HasEquivs.
  - exact TwoTriangles.
  - intros A B f. exact {i : IsEquiv f & OtherTriangle (Build_Equiv A B f i)}.
  - intros A B x. exact x.1.
  - intros A B x. exact (equiv_isequiv x.1; x.2).
  - intros A B f i. exact (Build_Equiv A B f i.1; i.2).
  - intros A B f i. reflexivity.
  - intros A B x. exact (backward x).
  - intros A B x. exact (eissect x.1).
  - intros A B x. exact (eisretr x.1).
  - intros A B f g r s.
    exact (isequiv_adjointify f g r s;
           (add_triangle (equiv_adjointify f g r s)).2).
Defined.

Definition generic_inverse {A B} (x : TwoTriangles A B) : TwoTriangles B A
  := @cate_inv Type _ _ _ _ hasequivs_triangles A B x.

Section Generic.
  Context {A B : Type} (x : TwoTriangles A B).

  Definition generic_map
    : equiv_fun (generic_inverse x).1 = equiv_fun (swap x).1 := idpath.
  Fail Definition generic_swap : generic_inverse x = swap x := idpath.
  Fail Definition generic_twice
    : generic_inverse (generic_inverse x) = x := idpath.

  (** Here the source of the reversed equivalence is [B]. *)
  Definition path_generic_swap `{Funext} `{IsTrunc 1 B}
    : generic_inverse x = swap x.
  Proof.
    apply path_sigma_hprop, path_equiv. reflexivity.
  Defined.
End Generic.
