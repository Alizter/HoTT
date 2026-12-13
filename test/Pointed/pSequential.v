From HoTT Require Import Basics.Overture Pointed.

Local Open Scope pointed_scope.

(** Forming the colimit and dropping a stage preserve the universe of the terms. *)
Succeed Definition test_colimit@{u |} (A : pSequence@{u}) : pType@{u}
  := pSeqColimit@{u} A.

Succeed Definition test_tail@{u |} (A : pSequence@{u})
  : pSeqColimit (pseq_succ A) <~>* pSeqColimit A
  := pequiv_pseq_colimit_succ@{u} A.

(** Recursion does not impose an ordering on the source and target universes. *)
Succeed Definition test_rec@{u v |} (A : pSequence@{u}) (X : pType@{v})
  : pSeqCocone@{u v} A X -> (pSeqColimit A ->* X)
  := @pseq_colimit_rec@{u v} A X.

Succeed Definition test_equiv_rec@{u v w | u <= w, v <= w} `{Funext}
  (A : pSequence@{u}) (X : pType@{v}) (C : pSeqCocone A X)
  : equiv_pseq_colimit_rec@{u v w} A X C = pseq_colimit_rec C
  := idpath.

(** The larger universe is for the functor on [pType], not the loop spaces. *)
Succeed Definition test_loops@{u v | u < v} (A : pSequence@{u})
  : pSeqColimit (pseq_loops@{u v} A) ->* loops (pSeqColimit A)
  := pseq_colimit_loops@{u v} A.
