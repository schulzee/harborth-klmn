import Published567Marks

/-! §2. Closed gaps between consecutive marked intervals are pairwise
disjoint. Their compact images miss every marked point. -/
namespace Harborth.Arc.Disks
open Harborth.Upper Harborth.EvenStage.RealTierGeometry
noncomputable section
variable {I : Type} {g : unitInterval → Point} {t : I → unitInterval} {U : I → Set Point}

def Consecutive (t : I → unitInterval) (i j : I) :=
  t i < t j ∧ ∀ k, t k ≤ t i ∨ t j ≤ t k

abbrev Gaps (t : I → unitInterval) := {p : I × I // Consecutive t p.1 p.2}

namespace Marks
variable (M : Marks g t U)

def link (M : Marks g t U) (p : Gaps t) := g '' Set.Icc (M.b p.val.1) (M.a p.val.2)

theorem compact (cg : Continuous g) (p : Gaps t) : IsCompact (M.link p) :=
  isClosed_Icc.isCompact.image cg

theorem arc (cg : Continuous g) (ig : Function.Injective g) (p : Gaps t) :
    Collar.Arc (g (M.b p.val.1)) (g (M.a p.val.2)) (M.link p) :=
  piece cg ig (M.gap _ _ p.property.1)

theorem avoids (ig : Function.Injective g) (p : Gaps t) (i : I) : g (t i) ∉ M.link p := by
  rintro ⟨u,hu,eq⟩
  rw [ig eq] at hu
  have lt := p.property.1
  rcases p.property.2 i with low|high
  · exact (M.right _ (lt.trans_le (unitInterval.le_one _))).1.not_ge (hu.1.trans low)
  · exact (M.left _ ((unitInterval.nonneg _).trans_lt lt)).2.not_ge (high.trans hu.2)

private lemma ordered (inj : Function.Injective t) {p q : Gaps t} (ne : p ≠ q)
    (h : t p.val.1 ≤ t q.val.1) : M.a p.val.2 < M.b q.val.1 := by
  have same (eq : t p.val.1 = t q.val.1) : False := by
    have s := (p.property.2 q.val.2).resolve_left (eq.trans_lt q.property.1).not_ge
    have r := (q.property.2 p.val.2).resolve_left (eq.symm.trans_lt p.property.1).not_ge
    exact ne (Subtype.ext (Prod.ext (inj eq) (inj (le_antisymm s r))))
  have diff := (p.property.2 q.val.1).resolve_left (lt_of_le_of_ne h same).not_ge
  exact (M.left _ ((unitInterval.nonneg _).trans_lt p.property.1)).2.trans_le
    (diff.trans (M.contains _).2)

theorem disjoint (ig : Function.Injective g) (inj : Function.Injective t) :
    Pairwise fun p q => Disjoint (M.link p) (M.link q) := by
  intro p q ne
  apply Set.disjoint_left.mpr
  rintro _ ⟨s,hs,rfl⟩ ⟨u,hu,eq⟩
  rw [ig eq] at hu
  rcases le_total (t p.val.1) (t q.val.1) with h|h
  · exact (M.ordered inj ne h).not_ge (hu.1.trans hs.2)
  · exact (M.ordered inj ne.symm h).not_ge (hs.1.trans hu.2)

#print axioms arc
#print axioms avoids
#print axioms disjoint
end Marks
end
end Harborth.Arc.Disks
