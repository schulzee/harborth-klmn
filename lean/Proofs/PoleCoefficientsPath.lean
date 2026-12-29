import PoleCoefficientsTier
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] {a d m n : ℕ}

lemma separated {B P : Pairing K m n} (hp : Path P) :
    ∃ (R : Fin m → EdgeVec K m n) (C : Fin n → EdgeVec K m n),
      ∀ p i q j, lift B P p i q j = R p q j + C i q j := by
  obtain ⟨s,u,h⟩ := hp.1
  refine ⟨fun p q j => ∑ r, ∑ t, s p r t * B r t q j,
    fun i q j => ∑ r, ∑ t, u i r t * B r t q j, ?_⟩
  intros
  simp only [lift,h,add_mul,sum_add_distrib]

lemma reduce_mask (R : Fin m → K) (C : Fin n → K)
    (W : Fin m → Fin n → K) (H : Fin n → K)
    (hc : ∀ p, ∑ i, W p i = 0) (hr : ∀ i, ∑ p, W p i = H i) :
    ∑ p, ∑ i, (R p + C i) * W p i = ∑ i, C i * H i := by
  simp only [add_mul,sum_add_distrib,← Finset.mul_sum,hc,mul_zero,zero_add]
  rw [sum_comm]
  simp only [← Finset.mul_sum,hr]

variable (D : Data K (2*a+1) (2*d))
    (R : Fin (2*a+1) → EdgeVec K (2*a+1) (2*d))
    (C : Fin (2*d) → EdgeVec K (2*a+1) (2*d))
    (J : Coeff K a d 2)

def vertical (r t : ℕ) (q : Fin (2*a+1)) :=
  ∑ i, ∑ j, lagrangeWeight D.u i * lagrangeWeight D.u j * C i q j *
    (D.u i - D.u j) * D.u i ^ r * D.u j ^ t * top J (D.u i) (D.u j) (D.x q)

theorem tier_two (ha : 2 ≤ a) (hl : ∀ p i q j, D.lift p i q j = R p q j + C i q j)
    {r : ℕ} (hr : r+4 ≤ d) (t l : ℕ) :
    D.key J r t (a-2) l = ∑ q, lagrangeWeight D.x q * D.x q ^ l * vertical D C J r t q := by
  unfold Data.key moment Data.strip vertical
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm_cycle]
  conv_rhs => rw [sum_comm]
  -- Move the second column to the outside.
  refine sum_congr rfl fun j _ => ?_
  let A := lagrangeWeight D.x q * D.x q ^ l * lagrangeWeight D.u j * D.u j ^ t
  let W := fun p i => A * (lagrangeWeight D.x p * D.x p ^ (a-2) * (D.x p - D.x q)) *
    (lagrangeWeight D.u i * D.u i ^ r * (D.u i - D.u j)) *
    eval J (D.u i) (D.x p) (D.u j) (D.x q)
  let H := fun i => A * (lagrangeWeight D.u i * D.u i ^ r * (D.u i - D.u j)) *
    top J (D.u i) (D.u j) (D.x q)
  have hc (p) : ∑ i, W p i = 0 := by
    unfold W
    simp only [mul_assoc (A * _),← Finset.mul_sum]
    rw [col_sum D.hu J _ _ _ hr,mul_zero]
  have hs (i) : ∑ p, W p i = H i := by
    unfold H
    rw [← row_sum D.hx ha,Finset.mul_sum]
    exact sum_congr rfl fun p _ => by unfold W; ring
  calc
    _ = ∑ p, ∑ i, (R p q j + C i q j) * W p i := by
      refine sum_congr rfl fun p _ => sum_congr rfl fun i _ => ?_
      rw [hl]; unfold W A; ring
    _ = ∑ i, C i q j * H i := reduce_mask _ _ W H hc hs
    _ = _ := by
      exact sum_congr rfl fun i _ => by unfold H A; ring

open Polynomial in
theorem top_interpolation (ha : 3 ≤ a)
    (hl : ∀ p i q j, D.lift p i q j = R p q j + C i q j)
    (h : D.Keys 1 J) {r t : ℕ} (hr : r+4 ≤ d) (ht : t ≤ d+1) :
    ∃ P : K[X], P.natDegree ≤ a-3 ∧ ∀ q, P.eval (D.x q) = vertical D C J r t q := by
  apply interpolate_null D.hx (by omega)
  intro l hb
  rw [← tier_two D R C J (by omega) hl hr]
  exact h 2 le_rfl r t _ l (by omega) (by omega) (by omega) (by omega)
end
end Harborth.PoleCoefficients
