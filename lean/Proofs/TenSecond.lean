import TenSecondTrace
import TenSecondKey
import TenSecondRecovered
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] (D : Data K 9 10) (r : Row) (t : Col) {J B : Arr K}
variable [CharP K 2]

theorem first_tests {adj : Adjacency D.matrix}
    (fit : Fits (D.along (root r t)) J) (ng : NoG J)
    (tr : Data.RowTrace (a:=4) (d:=5) (D.along (root r t)) adj (eval J))
    (z : ZeroRows D J) (recov : Recovered D r t J) :
    FirstTests (D.along (root r t)) J := by
  intro p q k l hk hl rg
  rcases rg with ⟨hp,hq⟩|⟨rfl,rfl⟩|⟨hp,hk'⟩|⟨rfl,hq,hk'⟩
  · by_cases le : p ≤ 2
    · exact low_first D r t fit ng p q k l le hq hk hl
    obtain rfl : p = 3 := by omega
    by_cases lo : q ≤ 2
    · rw [threeE _ tr z q k l lo hk hl]
      exact low_first D r t fit ng q 3 k l lo le_rfl hk hl
    obtain rfl : q = 3 := by omega
    exact equalE _ tr z _ _ _ (by decide) hk hl
  · exact equalE _ tr z _ _ _ (by decide) hk hl
  · apply cyclicE D r t _ _ _ _ hp
    intro i j a b ne
    have hz := mt (ng i j a b) ne
    have := i.isLt
    have := a.isLt
    omega
  · exact recoveredE D r t ng recov _ _ _ hq hk' hl

theorem second_tests {adj : Adjacency D.matrix}
    (fit : Fits (D.along (root r t)) J) (ng : NoG J)
    (tr : Data.RowTrace (a:=4) (d:=5) (D.along (root r t)) adj (eval J))
    (z : ZeroRows D J) (recov : Recovered D r t J) (cap : NextCap B) (div : Divided J B) :
    FirstTests (D.along (root r t)) J ∧ Key (D.along (root r t)) B ∧ Low (D.along (root r t)) B := by
  have f := first_tests D r t fit ng tr z recov
  exact ⟨f,second_key _ cap div f,second_low D r t cap div f⟩

#print axioms first_tests
#print axioms second_tests
end
end Harborth.EvenStage.Ten
