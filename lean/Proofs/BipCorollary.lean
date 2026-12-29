import HarborthArc
import BaseReal
import BipExact

/-! K2mn, Corollary 4.2. The reductions of Yang–Wang and Yang–Lu–Chen–Yang
are explicit hypotheses. The three latter inequalities are multiplied by
four, with all negative terms moved to the other side. -/
namespace Harborth.Bip
open Harborth.MainConjecture

theorem one_formula (m n : ℕ) :
    H 1 m n = Z (m+1) (n+1) - m/2 * (n/2) := by
  have h : H 1 m n + m/2 * (n/2) = Z (m+1) (n+1) := by
    simp only [H, Z, z_add, show z 1 = 0 from rfl, one_mul, mul_one]
    ring
  omega

def H11 (m n : ℕ) := H 2 m n + m/2 * (n/2)

private lemma half1 (a : ℕ) : (2*a+1)/2 = a := by omega
private lemma half2 (a : ℕ) : (2*a+2)/2 = a+1 := by omega
private lemma ze2 (a : ℕ) : z (2*a+2) = (a+1)*a := by
  unfold z; congr 1 <;> omega
private lemma ze3 (a : ℕ) : z (2*a+3) = (a+1)*(a+1) := by
  unfold z; congr 1 <;> omega
private lemma ze5 (a : ℕ) : z (2*a+5) = (a+2)*(a+2) := by
  unfold z; congr 1 <;> omega

theorem ee_value (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (a : Even m) (b : Even n) :
    4*(Z (m+1) (n+3) + Z (m+3) (n+1)) =
      8*H11 m n + 4*m*n + m^2 + n^2 := by
  obtain ⟨i,rfl⟩ : ∃ i, m = 2*i+2 := by obtain ⟨i,rfl⟩ := a; exact ⟨i-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, n = 2*j+2 := by obtain ⟨j,rfl⟩ := b; exact ⟨j-1,by omega⟩
  simp only [H11, Arc.formula, Z, add_assoc, half2, ze2, ze3, ze5]
  ring

theorem oo_value (m n : ℕ) (a : Odd m) (b : Odd n) :
    4*(H 1 (m+1) (n+1) + H 2 m n + 1) =
      8*H11 m n + (m+1)*(n+1) := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  simp only [H11, H, one_mul, show z 1 = 0 from rfl,
    show z 2 = 0 from rfl, add_assoc, z_odd, half1, half2, ze2, show ∀ k : ℕ, 2*k/2 = k by intro k; omega]
  ring

theorem eo_value (m n : ℕ) (hm : 0 < m) (a : Even m) (b : Odd n) :
    4*(Z (m+1) (n+2) + Z (m+3) (n+2) + 2*H 2 m n) =
      16*H11 m n + 4*m*(n+1) + (n+1)^2 := by
  obtain ⟨i,rfl⟩ : ∃ i, m = 2*i+2 := by obtain ⟨i,rfl⟩ := a; exact ⟨i-1,by omega⟩
  obtain ⟨j,rfl⟩ := b
  simp only [H11, Arc.formula, Z, add_assoc, z_odd, half1, half2, ze2, ze3, ze5]
  ring


/-- The external implication in part (a), for the ordinary PL model. -/
def YangWang : Prop :=
  (∀ m n : ℕ, 0 < m → 0 < n → cr m n = Z m n) →
  ∀ m n : ℕ, 0 < m → 0 < n → BasePaper.ordinary 1 m n = H 1 m n

theorem cor42a (yw : YangWang) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    BasePaper.ordinary 1 m n = H 1 m n ∧ Upper.rectilinear 1 m n = H 1 m n ∧
      H 1 m n = Z (m+1) (n+1) - m/2 * (n/2) := by
  have h := yw (fun x y _ _ => (exact_formula x y).1) m n hm hn
  exact ⟨h,le_antisymm (Upper.rectilinear_le _ _ _)
    (h.ge.trans (BasePaper.drawings.inclusion (by decide) hm hn)), one_formula m n⟩

/-- The parity reductions of YLCY22, Corollary 3. The four-partite
    crossing number q is a parameter. The mixed case allows either order. -/
structure ParityReductions (q : ℕ → ℕ → ℕ) : Prop where
  ee : ∀ m n, 0 < m → 0 < n → Even m → Even n →
    4*(cr (m+1) (n+3) + cr (m+3) (n+1)) ≤ 8*q m n + 4*m*n + m^2 + n^2
  oo : ∀ m n, 0 < m → 0 < n → Odd m → Odd n →
    4*(BasePaper.ordinary 1 (m+1) (n+1) + Arc.cr m n + 1) ≤ 8*q m n + (m+1)*(n+1)
  eo : ∀ m n, 0 < m → 0 < n → Even m → Odd n →
    ∀ k, k = q m n ∨ k = q n m →
    4*(cr (m+1) (n+2) + cr (m+3) (n+2) + 2*Arc.cr m n) ≤
      16*k + 4*m*(n+1) + (n+1)^2

theorem four_lower (yw : YangWang) {q : ℕ → ℕ → ℕ} (red : ParityReductions q)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) : H11 m n ≤ q m n := by
  have mix (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (ex : Even x) (oy : Odd y)
      (k : ℕ) (hk : k = q x y ∨ k = q y x) : H11 x y ≤ k := by
    have t := red.eo x y hx hy ex oy k hk
    rw [(exact_formula _ _).1, (exact_formula _ _).1, (Arc.k2mn x y hx hy).1,
      eo_value x y hx ex oy] at t
    omega
  rcases Nat.even_or_odd m with a|a <;> rcases Nat.even_or_odd n with b|b
  · have t := red.ee m n hm hn a b
    rw [(exact_formula _ _).1, (exact_formula _ _).1, ee_value m n hm hn a b] at t
    omega
  · exact mix m n hm hn a b _ (.inl rfl)
  · have symm : H11 m n = H11 n m := by simp only [H11, Arc.formula]; ring
    rw [symm]
    exact mix n m hn hm b a _ (.inr rfl)
  · have t := red.oo m n hm hn a b
    rw [(cor42a yw (m+1) (n+1) (by omega) (by omega)).1,
      (Arc.k2mn m n hm hn).1, oo_value m n a b] at t
    omega

/-- The four-partite inclusion and straight-line upper bound remain explicit. -/
theorem cor42b (yw : YangWang) {q s : ℕ → ℕ → ℕ} (red : ParityReductions q)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (incl : q m n ≤ s m n)
    (upper : s m n ≤ H11 m n) :
    q m n = H11 m n ∧ s m n = H11 m n ∧ H11 m n = H 2 m n + m/2 * (n/2) := by
  have lower := four_lower yw red m n hm hn
  exact ⟨le_antisymm (incl.trans upper) lower, le_antisymm upper (lower.trans incl), rfl⟩

#print axioms one_formula
#print axioms ee_value
#print axioms oo_value
#print axioms eo_value
#print axioms cor42a
#print axioms cor42b
end Harborth.Bip
