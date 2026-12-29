import FourColumnInversionDefs
import ResidueDoubleBasics

namespace Harborth.BasePaper.Spoke.Four
open Harborth.ResidueDouble Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {a h : ℕ}

private lemma bound (p : I a h) : p.k ≤ h+2 := by
  have := p.hk
  omega

private lemma extreme (p : I a h) (k : p.k = h+2) (v y : K) (hv : v ≠ 0) :
    orig p v y = v^2 * (1+y/v)^3 * y^(p.j-2) := by
  have b : 2 ≤ p.j := by have := p.hk; omega
  have e : col p = 3 := by unfold col; omega
  rw [orig,e,div_pow,show v^p.j = v^2 * v^(p.j-2) by rw [← pow_add,Nat.add_sub_of_le b]]
  field_simp

theorem residue [CharP K 2] (U : I a h → I a h → K) (sp : Supported U)
    (x v y : K) (hx : x ≠ 0) (hv : v ≠ 0) :
    raw U x x v y = v^2 * (1+y/v)^3 * D1 U x y := by
  unfold raw D1
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  by_cases n : U p q = 0
  · simp [n]
  have z := sp p q n
  have vq := bound q
  by_cases k : p.k+1 = h
  · have e : col p = 0 := by unfold col; omega
    rw [if_pos k,extreme q (by omega) v y hv,orig,div_self hx,e,pow_zero,one_pow]
    ring
  · have e : col p ≠ 0 := by unfold col; omega
    rw [if_neg k,orig,div_self hx,CharTwo.add_self_eq_zero,zero_pow e]
    simp

theorem D1_vanish (U : I a h → I a h → K) (_sp : Supported U)
    (r : K) (s : Fin (2*a+1) → K) (hs : Function.Injective s)
    (z : ∀ i, D1 U r (s i) = 0) : ∀ y, D1 U r y = 0 := by
  have deg : Deg a (D1 U r) := by
    unfold D1
    apply Deg.sum
    intro p
    apply Deg.sum
    intro q
    by_cases k : p.k+1 = h
    · refine ⟨C (U p q * r^p.j) * X ^ (q.j-2), (natDegree_C_mul_le _ _).trans ?_, ?_⟩
      · rw [natDegree_X_pow]; have := q.hj; omega
      · intro t; simp [k]
    · exact ⟨0,by simp,fun _ => by simp [k]⟩
  exact deg.zero hs (by rw [Fintype.card_fin]; omega) z

#print axioms residue
#print axioms D1_vanish
end
end Harborth.BasePaper.Spoke.Four
