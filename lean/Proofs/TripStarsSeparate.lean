import TripStarsIndex

namespace Harborth.TripArc.Dart
open Harborth.Ribbon Harborth.Ribbon.Straight
variable {l m n N : ℕ} {D : Drawing l m n} (M : Mesh D N)

private theorem sep_four {a b c d : Idx l m n N}
    (ab : a ≠ b) (cd : c ≠ d) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    Segment.Separate (seg (M.q a) (M.q b)) (seg (M.q c) (M.q d)) :=
  separated (M.hx.ne ab) (M.hx.ne cd) (M.hx.ne ac) (M.hx.ne ad) (M.hx.ne bc) (M.hx.ne bd)
    (M.det _ _ _ ab ac bc) (M.det _ _ _ ab ad bd)
    (M.det _ _ _ cd ac.symm ad.symm) (M.det _ _ _ cd bc.symm bd.symm)

theorem sep_free {e d : H l m n} (h : src e ≠ src d ∧ edge e ≠ edge d) (i j : Fin (N+1)) :
    Segment.Separate (part M.q e i) (part M.q d j) :=
  sep_four M ((node_inj e).ne Fin.castSucc_lt_succ.ne) ((node_inj d).ne Fin.castSucc_lt_succ.ne)
    (free_ne h _ _) (free_ne h _ _) (free_ne h _ _) (free_ne h _ _)

theorem sep_sibling {e d : H l m n} (h : siblings e d) (i j : Fin (N+1)) (hi : i ≠ 0) :
    Segment.Separate (part M.q e i) (part M.q d j) :=
  sep_four M ((node_inj e).ne Fin.castSucc_lt_succ.ne)
    ((node_inj d).ne Fin.castSucc_lt_succ.ne)
    (sibling_ne h _ _ (Fin.castSucc_ne_zero_iff.mpr hi)) (sibling_ne h _ _ (Fin.castSucc_ne_zero_iff.mpr hi))
    (sibling_ne h _ _ (Fin.succ_ne_zero i)) (sibling_ne h _ _ (Fin.succ_ne_zero i))

#print axioms sep_free
#print axioms sep_sibling
end Harborth.TripArc.Dart
