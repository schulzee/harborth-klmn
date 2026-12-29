import NineQuadratic
import TenAffine

/-! Ten-column quadratic auxiliary equations give gauges outside five target rows. -/
namespace Harborth.EvenStage.Ten
open Harborth.EvenStage.Nine

theorem gauge {K : Type} [Field K] [Infinite K] [CharP K 2] [Algebra (ZMod 2) K]
    (D : Data K 9 10) (r : Row) (t : Col) (P : Fin 3 → Fin 3 → K)
    (ind : AlgebraicIndependent (ZMod 2) D.x) (F : Subfield K) (hx : ∀ i, D.x i ∈ F)
    (hu : AlgebraicIndependent F D.u) (aux : Aux D r t (value P)) :
    ∃ T : Finset Row, T.card ≤ 5 ∧ ∃ (d : Row → Row → K) (c b : Row → Col → K),
      ∀ p q j, p ≠ q → q ∉ T → value P (D.x p) (D.u j) ≠ 0 →
        (if hmask D r t p j q then (1:K) else 0) = d p q + c p j + b q j := by
  by_cases z : P = 0
  · exact ⟨∅,by simp,0,0,0,by simp [z,value]⟩
  obtain ⟨L,eq⟩ := Nine.across D r t 0 P (by simpa using aux)
  have ne : co P ≠ 0 := fun h => z (funext fun i => funext fun j => congrFun (congrFun h j) i)
  have ref := quadratic_reference D.x ind F hx D.u hu (slices D r t) (co P) L eq ne
  obtain ⟨T,hT,B,g⟩ := Nine.collect ind _ _ ref
  choose c b eg using g
  refine ⟨T,hT,fun p q => if B p q then 1 else 0,fun p j => if c j p then 1 else 0,
    fun q j => if b j q then 1 else 0,?_⟩
  intro p q j pq nq nv
  rw [Nine.co_value] at nv
  exact Nine.split_bit _ _ _ _ (eg j p q pq nq nv)

#print axioms gauge
end Harborth.EvenStage.Ten
