import EvenStage
import Mathlib.Algebra.Polynomial.Bivariate

/-! Card 202, Lemma 4. A common power of the translated linear factor
lowers the degree available in the leading coefficient of each slice. -/
namespace Harborth.EvenStage
open Polynomial
noncomputable section
variable {K : Type} [Field K]

lemma swap_coeff (P : K[X][X]) (i j : ℕ) :
    ((Bivariate.swap P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial n x =>
    induction x using Polynomial.induction_on' with
    | add p q hp hq => simp [hp,hq]
    | monomial m y =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases a : i=m <;> by_cases b : j=n <;> simp [coeff_monomial,a,b,eq_comm]

lemma leading_shift {P : K[X][X]} {t i N : ℕ}
    (h : (X+C X)^t ∣ P) (hn : P.natDegree ≤ N) (hit : (P.coeff N).coeff i ≠ 0) :
    i+t ≤ (Bivariate.swap P).natDegree := by
  have top : P.natDegree = N := le_antisymm hn (le_natDegree_of_ne_zero
    (fun e => hit (by rw [e,coeff_zero])))
  rw [← top] at hit
  change P.leadingCoeff.coeff i ≠ 0 at hit
  obtain ⟨Q,rfl⟩ := h
  have nz : Q ≠ 0 := by intro e; simp [e] at hit
  rw [leadingCoeff_mul,((monic_X_add_C (X : K[X])).pow t).leadingCoeff,one_mul] at hit
  have hi : (Bivariate.swap Q).coeff i ≠ 0 := by
    intro e
    apply hit
    rw [leadingCoeff,← swap_coeff,e,coeff_zero]
  rw [map_mul,map_pow,map_add,Bivariate.swap_X,Bivariate.swap_Y,add_comm (C X),
    natDegree_mul (pow_ne_zero _ (monic_X_add_C _).ne_zero) (by simpa using nz),
    natDegree_pow,natDegree_X_add_C,mul_one,add_comm]
  exact Nat.add_le_add_left (le_natDegree_of_ne_zero hi) _

variable {ι : Type} [Fintype ι]
def shiftSlice (c : ι → K[X]) (e : ι → ℕ) : K[X][X] :=
  ∑ r, (c r).map C * (X+C X)^e r

theorem leading_source (c : ι → K[X]) (e : ι → ℕ) {t i N : ℕ}
    (low : ∀ r, c r ≠ 0 → t ≤ e r) (deg : (shiftSlice c e).natDegree ≤ N)
    (hit : ((shiftSlice c e).coeff N).coeff i ≠ 0) : ∃ r, c r ≠ 0 ∧ i+t ≤ e r := by
  have factor : (X+C X)^t ∣ shiftSlice c e := by
    apply Finset.dvd_sum
    intro r _
    by_cases z : c r = 0
    · simp [z]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (low r z)) _
  have d := leading_shift factor deg hit
  have ne : shiftSlice c e ≠ 0 := by intro h; simp [h] at hit
  let M := (Bivariate.swap (shiftSlice c e)).natDegree
  have nz : (Bivariate.swap (shiftSlice c e)).coeff M ≠ 0 :=
    leadingCoeff_ne_zero.mpr (by simpa using ne)
  rw [shiftSlice,map_sum,finsetSum_coeff] at nz
  obtain ⟨r,_,hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  refine ⟨r,fun h => by simp [h] at hr,d.trans ?_⟩
  have hi := le_natDegree_of_ne_zero hr
  rw [map_mul,Bivariate.swap_map_C,map_pow,map_add,Bivariate.swap_X,
    Bivariate.swap_Y,add_comm (C X)] at hi
  exact hi.trans ((natDegree_C_mul_le _ _).trans (by rw [natDegree_pow,natDegree_X_add_C,mul_one]))

#print axioms leading_source
end
end Harborth.EvenStage
