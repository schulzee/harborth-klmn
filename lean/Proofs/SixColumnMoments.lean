import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.CharP.Two
/-! Six-column base, §3.2. The path tests and the six column moments. -/
namespace Harborth.SixColumn
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a : ℕ}

abbrev Tests (K : Type) := ℕ → ℕ → ℕ → ℕ → K

def Tiers (a : ℕ) (F : Tests K) : Prop :=
  ∀ p q k l, p ≤ 2 → p+q ≤ 4 → k < a → l < a →
    F (p+1) q k l + F p (q+1) k l = 0

lemma tier_cancel {F : Tests K} (ht : Tiers a F)
    (hz : ∀ q k l, q ≤ 5 → k < a → l < a → F 0 q k l = 0) :
    ∀ p q k l, p ≤ 3 → p+q ≤ 5 → k < a → l < a → F p q k l = 0 := by
  intro p
  induction p with
  | zero => exact fun q k l _ h => hz q k l (by omega)
  | succ p ih =>
    intro q k l hp hq hk hl
    rw [CharTwo.add_eq_zero.mp (ht p q k l (by omega) (by omega) hk hl)]
    exact ih _ _ _ (by omega) (by omega) hk hl

def step (H : Tests K) : Tests K :=
  fun p q k l => H p q (k+1) l + H p q k (l+1)

lemma symmetric_of_step {H : Tests K} (ht : Tiers (a-1) (step H))
    (hz : ∀ q k l, q ≤ 5 → k < a → l < a → H 0 q k l = 0)
    (p q : ℕ) (hp : p ≤ 3) (hq : q ≤ 2) :
    ∀ k l, k < a → l < a → H p q k l = H p q l k := by
  have s (k l : ℕ) (hk : k+1 < a) (hl : l+1 < a) :
      H p q (k+1) l = H p q k (l+1) := by
    apply CharTwo.add_eq_zero.mp
    exact tier_cancel ht (by
      intro q k l hq hk hl
      simp only [step,hz q (k+1) l hq (by omega) (by omega),
        hz q k (l+1) hq (by omega) (by omega),add_zero])
      p q k l hp (by omega) (by omega) (by omega)
  have aux (d k : ℕ) (hd : k+d < a) : H p q (k+d) k = H p q k (k+d) := by
    induction d using Nat.strong_induction_on generalizing k with
    | h d ih =>
      match d with
      | 0 => rfl
      | 1 => exact s k k hd hd
      | d+2 =>
        rw [show k+(d+2) = k+d+1+1 by omega,
          s (k+d+1) k (by omega) (by omega), ← s k (k+d+1) (by omega) (by omega),
          show k+d+1 = k+1+d by omega]
        exact ih d (by omega) (k+1) (by omega)
  intro k l hk hl
  rcases le_total l k with h|h
  · simpa [Nat.add_sub_of_le h] using aux (k-l) l (by omega)
  · simpa [Nat.add_sub_of_le h] using (aux (l-k) k (by omega)).symm

def moment (u b D : Fin 6 → K) (r : ℕ) := ∑ i, (b i ^ 2 * D i) * u i ^ r

omit [CharP K 2] in
lemma separate {u b D : Fin 6 → K} (hu : Function.Injective u) (hb : ∀ i, b i ≠ 0)
    (h : ∀ p q : ℕ, p ≤ 3 → q ≤ 2 → q ≤ p → p ≤ q+1 → moment u b D (p+q) = 0) :
    ∀ i, D i = 0 := by
  have e : (fun i => b i ^ 2 * D i) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hu
    intro r
    have t := h (r.val-r.val/2) (r.val/2) (by omega) (by omega) (by omega) (by omega)
    rw [show r.val-r.val/2+r.val/2 = r.val by omega] at t
    exact t
  intro i
  exact (mul_eq_zero.mp (congrFun e i)).resolve_left (pow_ne_zero _ (hb i))

theorem first_detector_tests {u b : Fin 6 → K} (hu : Function.Injective u) (hb : ∀ i, b i ≠ 0)
    {H : Tests K} {D : ℕ → ℕ → Fin 6 → K} (ht : Tiers (a-1) (step H))
    (hz : ∀ q k l, q ≤ 5 → k < a → l < a → H 0 q k l = 0)
    (master : ∀ p q k l, p ≤ 3 → q ≤ 2 → k < a → l < a →
      moment u b (D k l) (p+q) = H p q k l + H p q l k) :
    ∀ k l, k < a → l < a → ∀ i, D k l i = 0 := by
  intro k l hk hl
  apply separate hu hb
  intro p q hp hq _ _
  rw [master p q k l hp hq hk hl,symmetric_of_step ht hz p q hp hq k l hk hl,
    CharTwo.add_self_eq_zero]
end
end Harborth.SixColumn
