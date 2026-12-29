import EvenScalarLift
namespace Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d i : ℕ}
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))
variable (ind : G.Independent) (bin : Binary φ)
include ind bin
theorem odd_step (J : Coeff K) (f r : ℕ)
    (k m l b h : ℕ) (hk : k < a) (hm : m ≤ d) (hl : l ≤ a)
    (zero : ∀ t ≤ h+1, ∀ e g y, J f e g y ≠ 0 →
      G.bracket φ (part a d J f) (e+2*b) (g+(2*r+1)) (y+2*t) = 0) :
    G.bracket φ (part a d J f) (k+b) (m+r) (l+h) = 0 := by
  have z := G.odd_bracket φ ind bin (P := fun x v y => part a d J f x v y * v^r)
    (b := b) (h := h) (by
      convert G.odd_input φ J f b h r (zero _ (by omega)) using 1
      funext x v y; unfold times; ring)
    (by
      convert G.odd_input φ J f b (h+1) r (zero _ (by omega)) using 1
      funext x v y; unfold times; ring) hk hm hl
  refine Eq.trans ?_ z
  unfold bracket
  congr 1
  funext x v y
  ring

def Initial (P : Tri K) := ∀ k < a, ∀ m < d, ∀ l ≤ a, G.bracket φ P k m l = 0

theorem lift_D {J : Coeff K} (s : StageCaps a d (i+1) J)
    (base : G.Initial φ (part a d J d)) :
    ∀ k < a, ∀ m ≤ d, ∀ l ≤ a, G.bracket φ (part a d J d) k m l = 0 := by
  intro k hk m hm l hl
  apply G.odd_step φ ind bin J d 0 k m l 0 0 hk hm hl
  intro t ht e g y nz
  have := s _ _ _ _ nz
  exact base _ (by omega) _ (by omega) _ (by omega)

theorem lift_U (ha : 3 ≤ a) {J : Coeff K} (s : StageCaps a d (i+1) J)
    (base : G.Initial φ (part a d J (d+1))) :
    ∀ k ≤ a, ∀ m ≤ d+1, ∀ l ≤ a+1, G.bracket φ (part a d J (d+1)) k m l = 0 := by
  have round (r : ℕ) (hr : r ≤ 1)
      (prev : ∀ k < a, ∀ m < d+r, ∀ l ≤ a, G.bracket φ (part a d J (d+1)) k m l = 0)
      (k m l : ℕ) (hk : k ≤ a) (hm : m ≤ d) (hl : l ≤ a+1) :
      G.bracket φ (part a d J (d+1)) k (m+r) l = 0 := by
    obtain ⟨k',b,rfl,hk',hb⟩ : ∃ k' b, k = k'+b ∧ k' < a ∧ b ≤ 1 :=
      ⟨min k (a-1), k-(a-1),by omega,by omega,by omega⟩
    obtain ⟨l',h,rfl,hl',hh⟩ : ∃ l' h, l = l'+h ∧ l' ≤ a ∧ h ≤ 1 :=
      ⟨min l a, l-a,by omega,by omega,by omega⟩
    apply G.odd_step φ ind bin J (d+1) r k' m l' b h hk' hm hl'
    intro t ht e g y nz
    have := s _ _ _ _ nz
    exact prev _ (by omega) _ (by omega) _ (by omega)
  have first := round 0 (by decide) base
  intro k hk m hm l hl
  by_cases m0 : m ≤ d
  · exact first k m l hk m0 hl
  rw [show m = d+1 by omega]
  exact round 1 le_rfl (fun k hk m hm l hl =>
    first k m l hk.le (by omega) (by omega)) k d l hk le_rfl hl

#print axioms lift_U
#print axioms lift_D
end
end Harborth.EvenScalar.Grid
