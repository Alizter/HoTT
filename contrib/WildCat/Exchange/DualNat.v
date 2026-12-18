From HoTT Require Import Basics WildCat.Core WildCat.NatTrans WildCat.Opposite.

(** * Composition that commutes judgmentally with taking opposites

This experiment is independent of [Exchange]. An [Is1Natural] structure already stores two 2-cells for each naturality square, [isnat] and [isnat_tr]. Taking opposites exchanges them. The usual [nattrans_comp] pastes the forward squares, then reverses the result to fill the second field. That reversal need not compute to the pasting of the reverse squares. *)

(** Keep the ordinary components and forward square. For the reverse square, paste in the opposite categories using the same forward construction, with the transformations in opposite order. *)
Definition dual_comp {A B : Type} `{Is01Cat A, Is1Cat B}
  {F G K : A -> B} `{!Is0Functor F, !Is0Functor G, !Is0Functor K}
  (v : NatTrans G K) (u : NatTrans F G) : NatTrans F K.
Proof.
  nrefine (Build_NatTrans (trans_comp v u) _).
  snapply Build_Is1Natural'.
  - intros x y f; exact (isnat (nattrans_comp v u) f).
  - intros x y f.
    exact (is1natural_nattrans
      (nattrans_comp (nattrans_op u) (nattrans_op v)) y x f).
Defined.

Section Conversion.
  Context {A B : Type} `{Is01Cat A, Is1Cat B}
    {F G K : A -> B} `{!Is0Functor F, !Is0Functor G, !Is0Functor K}
    (v : NatTrans G K) (u : NatTrans F G).

  (** The comparison is on the whole [NatTrans], not just its components. Here and below a failed [idpath] tests conversion only; it does not disprove an equality. *)
  Goal nattrans_op (nattrans_comp v u)
    = nattrans_comp (nattrans_op u) (nattrans_op v).
  Proof.
    Fail exact idpath.
  Abort.

  Definition dual_comp_op
    : nattrans_op (dual_comp v u)
      = dual_comp (nattrans_op u) (nattrans_op v)
    := idpath.

  Context {x y : A} (f : x $-> y).

  Definition dual_comp_forward
    : isnat (dual_comp v u) f = isnat (nattrans_comp v u) f
    := idpath.

  (** The price is giving up the usual computation rule for the reverse witness. [Is1Natural] requires no equation relating its two fields. *)
  Definition nattrans_comp_reverse
    : isnat_tr (nattrans_comp v u) f = (isnat (nattrans_comp v u) f)^$
    := idpath.

  Goal isnat_tr (dual_comp v u) f = isnat_tr (nattrans_comp v u) f.
  Proof.
    Fail exact idpath.
  Abort.

  Goal isnat_tr (dual_comp v u) f = (isnat (dual_comp v u) f)^$.
  Proof.
    Fail exact idpath.
  Abort.
End Conversion.
