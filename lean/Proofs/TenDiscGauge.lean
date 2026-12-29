import TenDefs
import TenDiscRank
import EvenScalarDegrees

namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.EvenScalar Finset Discrepancy
noncomputable section
variable {K : Type} [Field K] (D : Data K 9 10) (r : Row) (t : Col)

def AffineGauge (P : Slice K) :=
  ∃ (d : Row → Row → K) (c : Row → Col → K) (b : Row → Col → K),
    ∀ p j q, p ≠ q → Discrepancy.root (D.x p) (atCol P (D.u j)) ≠ 0 →
      (if hmask D r t p j q then (1:K) else 0) = d p q + c p j + b q j

namespace Discrepancy
abbrev Terms (K : Type) := Row → Col → Row → K

def block (M : Terms K) (j : Col) (F : K → K → K → K) :=
  ∑ p, ∑ q, lagrangeWeight D.x p * lagrangeWeight D.x q * lagrangeWeight D.u j *
    M p j q * F (D.x p) (D.u j) (D.x q)

def total (M : Terms K) (F : K → K → K → K) := ∑ j, block D M j F

lemma sums (M : Terms K) (F : K → K → K → K) :
    total D M F = ∑ p, ∑ q, ∑ j, lagrangeWeight D.x p * lagrangeWeight D.x q *
      lagrangeWeight D.u j * M p j q * F (D.x p) (D.u j) (D.x q) := by
  unfold total block
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma replace {P : Slice K} (g : AffineGauge D r t P) :
    ∃ M : Terms K, (∀ p j q, p ≠ q → M p j q ≠ 0 → Discrepancy.root (D.x p) (atCol P (D.u j)) = 0) ∧
      ∀ F, Box 7 8 7 F → HH D r t F = total D M F := by
  obtain ⟨d,c,b,e⟩ := g
  refine ⟨fun p j q => (if hmask D r t p j q then (1:K) else 0) - (d p q + c p j + b q j),
    fun p j q ne nz => by by_contra h; exact nz (sub_eq_zero.mpr (e p j q ne h)),?_⟩
  intro F hf
  have hd : total D (fun p _ q => d p q) F = 0 := by
    rw [sums]
    refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
    have h := Deg.sum D.hu (by decide) (hf.middle (D.x p) (D.x q))
    rw [← mul_zero (lagrangeWeight D.x p * lagrangeWeight D.x q * d p q),← h,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hc : total D (fun p j _ => c p j) F = 0 := by
    unfold total block
    refine sum_eq_zero fun j _ => sum_eq_zero fun p _ => ?_
    have h := Deg.sum D.hx (by decide) (hf.last (D.x p) (D.u j))
    rw [← mul_zero (lagrangeWeight D.x p * lagrangeWeight D.u j * c p j),← h,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hb : total D (fun _ j q => b q j) F = 0 := by
    unfold total block
    refine sum_eq_zero fun j _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun q _ => ?_
    have h := Deg.sum D.hx (by decide) (hf.first (D.u j) (D.x q))
    rw [← mul_zero (lagrangeWeight D.x q * lagrangeWeight D.u j * b q j),← h,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [sums] at hd hc hb ⊢
  simp only [HH,mul_sub,sub_mul,mul_add,add_mul,sum_sub_distrib,sum_add_distrib,
    hd,hc,hb,add_zero,sub_zero]

#print axioms replace
end Discrepancy
end
end Harborth.EvenStage.Ten
