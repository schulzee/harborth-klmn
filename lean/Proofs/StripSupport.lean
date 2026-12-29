import StripSupportLine

/-! #120, support equivalences for all three factors in Lemma 1.
No characteristic or infinitude hypothesis is needed for this part. -/
namespace Harborth.BasePaper.Pencil.Strip
open MvPolynomial Harborth.Collision
noncomputable section
variable {K : Type} [Field K]
set_option maxHeartbeats 1200000

theorem support_δC (a b c : ℕ) (J : Collision.Poly K) :
    Support a b (c+1) (δC K * J) ↔ Support a b c J := by
  unfold Support
  simp only [δC,X,monomial_mul,one_mul]
  apply segment J _ _ 0 (by simp)
  · intro m x y hx hy lo hi px py
    obtain ⟨k,l,h⟩ := hx
    obtain ⟨p,q,g⟩ := hy
    have x₀ := h 0
    have x₁ := h 1
    have x₂ := h 2
    have x₃ := h 3
    have y₀ := g 0
    have y₁ := g 1
    have y₂ := g 2
    have y₃ := g 3
    simp [allowed] at x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ px py ⊢
    omega
  intro m hm
  simp [allowed] at hm ⊢
  omega

theorem support_δA (a b c : ℕ) (J : Collision.Poly K) :
    Support (a+1) b c (δA K * J) ↔ Support a b c J := by
  unfold Support
  unfold δA X
  apply segment J _ _ 1 (by simp)
  · intro m x y hx hy lo hi px py
    obtain ⟨k,l,h⟩ := hx
    obtain ⟨p,q,g⟩ := hy
    have x₀ := h 0
    have x₁ := h 1
    have x₂ := h 2
    have x₃ := h 3
    have y₀ := g 0
    have y₁ := g 1
    have y₂ := g 2
    have y₃ := g 3
    simp [allowed] at x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ px py ⊢
    omega
  intro m hm
  simp [allowed] at hm ⊢
  omega

theorem support_δB (a b c : ℕ) (J : Collision.Poly K) :
    Support a (b+1) c (δB K * J) ↔ Support a b c J := by
  unfold Support
  unfold δB X
  apply segment J _ _ 0 (by simp)
  · intro m x y hx hy lo hi px py
    obtain ⟨k,l,h⟩ := hx
    obtain ⟨p,q,g⟩ := hy
    have x₀ := h 0
    have x₁ := h 1
    have x₂ := h 2
    have x₃ := h 3
    have y₀ := g 0
    have y₁ := g 1
    have y₂ := g 2
    have y₃ := g 3
    simp [allowed] at x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ px py ⊢
    omega
  intro m hm
  simp [allowed] at hm ⊢
  omega

#print axioms support_δC
#print axioms support_δA
#print axioms support_δB
end
end Harborth.BasePaper.Pencil.Strip
