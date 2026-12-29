import ThreeOdd47FirstDirect

/-! R96 §8.2 shift in its alternating form. -/
namespace Harborth.ThreeOdd47.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}

def Move (_H : Lift G S ∨ Central G S) : Prop :=
  ∀ (r : ℕ) (f : Poly a b), f ∈ span a b
    (fun x y s t => x<a ∧ s<a ∧ y≤b ∧ t≤b ∧ (¬ Lift G S → y+t<2*b)) →
    M G (totalX S r * (f + rho f)) = test G S (r+1) (f + rho f)

end
end Harborth.ThreeOdd47.Slot.First
