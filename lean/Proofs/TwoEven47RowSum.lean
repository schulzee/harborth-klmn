import TwoEven47BridgeRow

/-! R95 §10. Sum of all positive levels for one axis, including an empty family. -/
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 Finset
noncomputable section
variable {a b : ℕ}

theorem row_sum {ι : Type} [Fintype ι] {R C : Pred} {G : B1 a b} (L : ι → Ordered.Slot a b)
    (h : ∀ i, ∃ T Z, Row G R C T Z ∧ tab Z = L i) :
    ∃ T Z, Row G R C T Z ∧ tab Z = ∑ i, L i := by
  choose T Z row eq using h
  let S : Tail a b :=
    { e := fun j => ∑ i, (T i).e j
      r := fun j => ∑ i, (T i).r j
      recurs := by
        intro j
        rw [mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun i _ => (T i).recurs j
      finite := ⟨a, fun j hj => sum_eq_zero fun i _ => stop (row i).reg hj⟩ }
  refine ⟨S, ∑ i, Z i, ?_, by simp only [map_sum,eq]⟩
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · exact fun j => Submodule.sum_mem _ fun i _ => (row i).reg.size j
  · intro j E he
    simp only [S,mul_sum,sum_mul,map_sum]
    exact sum_eq_zero fun i _ => (row i).reg.van j E he
  · exact fun j hj => Submodule.sum_mem _ fun i _ => (row i).edge j hj
  · simp only [S,← sum_add_distrib]
    exact Submodule.sum_mem _ fun i _ => (row i).diff
  · exact Submodule.sum_mem _ fun i _ => (row i).caps
  · exact Submodule.sum_mem _ fun i _ => (row i).bound
  · exact Submodule.sum_mem _ fun i _ => (row i).source

#print axioms row_sum
end
end Harborth.TwoEven47.Inject
