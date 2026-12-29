import BipUpper

/-! Card 223, Proposition 1. The exact ray predicate used by geom.py. -/
namespace Harborth.EvenStage.RealTierGeometry
open Harborth.Upper
noncomputable section
set_option maxHeartbeats 1100000

def wedge (x y : Point) : ℝ := x.1*y.2-x.2*y.1

def Hit (P Q x y : Point) : Prop :=
  0 < wedge (Q-P) y * wedge x y ∧ 0 < wedge (Q-P) x * wedge x y

def Rays (P Q x y : Point) : Prop :=
  ∃ t u : ℝ, 0 ≤ t ∧ 0 ≤ u ∧ P + t • x = Q + u • y

lemma hit_iff {P Q x y : Point} (hx : wedge (Q-P) x ≠ 0) (hy : wedge (Q-P) y ≠ 0) :
    Hit P Q x y ↔ Rays P Q x y := by
  constructor
  · rintro ⟨a,b⟩
    have k := right_ne_zero_of_mul a.ne'
    refine ⟨wedge (Q-P) y / wedge x y,wedge (Q-P) x / wedge x y,
      (div_pos_iff.mpr (mul_pos_iff.mp a)).le,(div_pos_iff.mpr (mul_pos_iff.mp b)).le,?_⟩
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
      field_simp <;> simp [wedge] <;> ring
  rintro ⟨t,u,ht,hu,e⟩
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at a b
  have l : wedge (Q-P) y = t * wedge x y := by
    simp only [wedge,Prod.fst_sub,Prod.snd_sub]
    linear_combination -y.2*a + y.1*b
  have r : wedge (Q-P) x = u * wedge x y := by
    simp only [wedge,Prod.fst_sub,Prod.snd_sub]
    linear_combination -x.2*a + x.1*b
  rw [l] at hy
  rw [r] at hx
  have z := mul_ne_zero_iff.mp hy
  unfold Hit
  rw [l,r,mul_assoc,mul_assoc]
  exact ⟨mul_pos (lt_of_le_of_ne ht z.1.symm) (mul_self_pos.mpr z.2),
    mul_pos (lt_of_le_of_ne hu (mul_ne_zero_iff.mp hx).1.symm) (mul_self_pos.mpr z.2)⟩

structure Regular {m n : ℕ} (P : Fin n → Point) (x : Fin m → Point) : Prop where
  transverse : ∀ i j, i ≠ j → ∀ p, wedge (P j-P i) (x p) ≠ 0
  opposite : ∀ i j, i ≠ j → ∀ p q, p ≠ q → wedge (x p) (x q) = 0 →
    wedge (P j-P i) (x p) * wedge (P j-P i) (x q) < 0

lemma regular_of_distinct {m n : ℕ} {P : Fin n → Point} {x : Fin m → Point}
    (transverse : ∀ i j, i ≠ j → ∀ p, wedge (P j-P i) (x p) ≠ 0)
    (distinct : ∀ p q, p ≠ q → ∀ t : ℝ, 0 < t → x p ≠ t • x q) : Regular P x := by
  refine ⟨transverse,?_⟩
  intro i j ij p q pq k
  let v := P j-P i
  have a : wedge v (x p) ≠ 0 := transverse i j ij p
  have b : wedge v (x q) ≠ 0 := transverse i j ij q
  apply lt_of_le_of_ne _ (mul_ne_zero a b)
  by_contra! h
  apply distinct p q pq (wedge v (x p) / wedge v (x q)) (div_pos_iff.mpr (mul_pos_iff.mp h))
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp <;>
    unfold wedge at k ⊢
  · linear_combination v.1 * k
  linear_combination v.2 * k

#print axioms hit_iff
#print axioms regular_of_distinct
end
end Harborth.EvenStage.RealTierGeometry
