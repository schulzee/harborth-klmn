import TripFour
import SpokeNoPole

namespace Harborth.BasePaper.Spoke
open Harborth.ParallelSmallOdd Pencil Coupled

def Witness (a d h L : ℕ) : Prop :=
    ∃ (D : TripArc.Stars (2*a+1) (2*d) (2*h+1)) (F : PolyMat (Base a d h) a d h) (m n : ℕ),
      (∀ p q, F p q = F q p) ∧ (∀ p, F p p = 0) ∧
      Vanish (grid a d h) (center a d h) D F ∧ Data (grid a d h) D F m n L

theorem Witness.bounds {a d h L} (w : Witness a d h L) :
    0 < L ∧ L ≤ h ∧ L < a ∧ L < d ∧ (L+1 < a ∨ L+1 < d) := by
  obtain ⟨D,F,m,n,_,_,_,data⟩ := w
  let := charTwo (2*a+1) (2*d) (2*h+1)
  have := data.strict
  have := data.bound
  exact ⟨data.high.positive,data.high.bound,by omega,by omega,data.caps (generic _ _ _).nt⟩

theorem failure {a d h : ℕ} (ha : 0 < a) (hd : 0 < d)
    (bad : ¬ ConditionI (2*a+1) (2*d) (2*h+1)) : ∃ L, Witness a d h L := by
  by_contra no
  apply bad
  apply (condition_iff a h d).mpr
  apply Valid.bc
  intro D
  by_contra ne
  obtain ⟨F,m,n,L,sy,z,van,data⟩ := pole_of_failure D ha hd ne
  exact no ⟨L,D,F,m,n,sy,z,van,data⟩

theorem condition_of_exclusion {a d h : ℕ} (ha : 0 < a) (hd : 0 < d)
    (ex : ∀ L, 0 < L → L ≤ h → L < a → L < d → (L+1 < a ∨ L+1 < d) →
      ¬ Witness a d h L) : ConditionI (2*a+1) (2*d) (2*h+1) := by
  by_contra ne
  obtain ⟨L,w⟩ := failure ha hd ne
  obtain ⟨p,b,r,c,s⟩ := w.bounds
  exact ex L p b r c s w

#print axioms Witness.bounds
#print axioms failure
#print axioms condition_of_exclusion
end Harborth.BasePaper.Spoke
