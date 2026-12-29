import TransitiveDetector
import Mathlib.Tactic

/-! Row removal in the weighted path-key formulation of #202. -/
namespace Harborth.EvenStage
open Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}

/-- Excess bounds (1), before the differences in the original support. -/
def caps (L F y G H : ℤ) : Prop :=
  F ≤ L ∧ y ≤ L ∧ G ≤ L ∧ H ≤ L ∧ F + G ≤ 0 ∧ y + H ≤ 0 ∧ F + H ≤ -1 ∧ y + G ≤ -1

def orig (a d L F y G H : ℤ) : Prop :=
  caps L F y G H ∧ F ≤ y+a-1 ∧ y ≤ F+d-1 ∧ G ≤ H+a-1 ∧ H ≤ G+d-1

def translated (L F y G H : ℤ) : Prop :=
  let t := max 0 (F + max 0 y)
  y+t ≤ L ∧ y+t+H ≤ 0 ∧ y+t+G ≤ -1 ∧
  F+max 0 y ≤ L ∧ F+max 0 y+G ≤ 0 ∧ F+max 0 y+H ≤ -1

def rowFirst (L F y G H : ℤ) : Prop :=
  caps L F y G H ∧ translated L F y G H ∧ translated L G H F y

def colFirst (L F y G H : ℤ) := rowFirst L y F H G

/-- Equation (4), including the endpoint improvement. -/
theorem positive_strip {a d L c y G H : ℤ}
    (_pos : 1 ≤ c) (ng : 1-d ≤ G) (nh : 1-a ≤ H) (h : rowFirst L c y G H) :
    G ≤ -c ∧ H ≤ -1-c ∧ y+H ≤ -1-c ∧ 2*y ≤ L-c ∧
    (c=d-1 → y+H ≤ -2-c) ∧ c ≤ min L (min (a-2) (d-1)) := by
  unfold rowFirst caps translated at h
  dsimp at h
  omega

/-- Equation (5), including the possible extra factor Y for y > t. -/
theorem residue_strip {L F y G H t b : ℤ} (pos : 1 ≤ t) (hit : t+b ≤ y)
    (nb : 0 ≤ b) (h : rowFirst L F y G H) :
    F ≤ L-2*t ∧ G ≤ -1-t-max 0 (F+t) ∧ H+b ≤ -t-max 0 (F+t) := by
  unfold rowFirst caps translated at h
  dsimp at h
  omega

/-- Either normalized slot order is a key of one of the listed tiers (Lemma 5f). -/
def tier (L F y G H : ℤ) : Prop :=
  ∃ c, 0 ≤ c ∧ c ≤ L ∧ F ≤ -c ∧ y ≤ -c ∧ G ≤ c ∧ H ≤ c

theorem half {L F y G H : ℤ} (h : caps L F y G H) (hl : 0 ≤ L) :
    tier L F y G H ∨ tier L G H F y := by
  unfold caps at h
  by_cases m : max F y ≤ max G H
  · left; refine ⟨max 0 (max G H),?_⟩; omega
  · right; refine ⟨max 0 (max F y),?_⟩; omega

lemma lag_product (x : Fin m → K) (i : Fin m) :
    lagrangeWeight x i = (∏ j, if j ≠ i then x i - x j else 1)⁻¹ := by
  rw [lagrangeWeight, ← Finset.filter_ne', Finset.prod_filter]

/-- A single linear factor cancels the extra node exactly. -/
lemma weight_del (x : Fin (m+1) → K) (hx : Function.Injective x) (p : Fin (m+1)) (i : Fin m) :
    lagrangeWeight x (p.succAbove i) * (x (p.succAbove i) - x p) =
      lagrangeWeight (x ∘ p.succAbove) i := by
  rw [lag_product, Fin.prod_univ_succAbove _ p, if_pos (p.succAbove_ne i).symm, lag_product,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr (hx.ne (p.succAbove_ne i))), mul_one]
  simp only [Fin.succAbove_right_injective.ne_iff, Function.comp_apply]

def moment (x : Fin m → K) (U : Fin m → Fin m → K) (k l : ℕ) :=
  ∑ i, ∑ j, (lagrangeWeight x i * x i ^ k) * (lagrangeWeight x j * x j ^ l) * U i j

theorem moment_del (x : Fin (m+1) → K) (hx : Function.Injective x) (p : Fin (m+1))
    (U : Fin (m+1) → Fin (m+1) → K) (k l : ℕ) :
    moment (x ∘ p.succAbove) (fun i j => U (p.succAbove i) (p.succAbove j)) k l =
      moment x U (k+1) (l+1) - x p * moment x U k (l+1) -
      x p * moment x U (k+1) l + x p ^ 2 * moment x U k l := by
  let g (i : Fin (m+1)) (t : ℕ) := lagrangeWeight x i * (x i - x p) * x i ^ t
  trans ∑ i, ∑ j, g i k * g j l * U i j
  · rw [Fin.sum_univ_succAbove _ p]
    simp only [g, sub_self, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succAbove _ p]
    simp only [sub_self, mul_zero, zero_mul, zero_add, weight_del x hx, Function.comp_apply]
  · simp only [moment, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold g
    ring

#print axioms half
#print axioms positive_strip
#print axioms residue_strip
#print axioms moment_del
end
end Harborth.EvenStage
