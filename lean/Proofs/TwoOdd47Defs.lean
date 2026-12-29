import ThreeOdd47Grid

/-! R98 §4. The two equal-width systems on an odd grid. -/
namespace Harborth.TwoOdd47
open Harborth.ThreeOdd47 Module Finset
noncomputable section
variable {a b n : ℕ}

def SA (B : B1 a b n) (v : Fin n) (j : ℕ) :=
  LinearMap.ker (zeroA a b (a+1-j) (b+1-j)).mulVecLin ⊓
    (LinearMap.range (zeroB a b (a+j) (b+j)).transpose.mulVecLin).comap
    (test B v (a+1-j) (b+1-j) (a+j) (b+j)).mulVecLin

def SB (B : B1 a b n) (v : Fin n) (j : ℕ) :=
  LinearMap.ker (zeroB a b (a+1-j) (b+1-j)).mulVecLin ⊓
    (LinearMap.range (zeroA a b (a+j) (b+j)).transpose.mulVecLin).comap
    (test B v (a+1-j) (b+1-j) (a+j) (b+j)).mulVecLin

def sigmaA (B : B1 a b n) (v : Fin n) (j : ℕ) := finrank (K a b) (SA B v j)
def sigmaB (B : B1 a b n) (v : Fin n) (j : ℕ) := finrank (K a b) (SB B v j)
def cost (B : B1 a b n) (v : Fin n) : ℤ :=
  ∑ i ∈ range (min a b), ((sigmaA B v (i+1) : ℤ) + sigmaB B v (i+1))

def SingleGrid : Prop :=
  ∀ {a b}, 2 ≤ a → 2 ≤ b → ∀ B : B1 a b 1, cost B 0 ≤ excess B

end
end Harborth.TwoOdd47

