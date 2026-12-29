import Even47Table
import CountSpaceMoment
import SixColumnOrthogonal

namespace Harborth.Even47
open Finset Polynomial Harborth.Paper2
noncomputable section
variable {ι κ k : Type} [Field k] [CharP k 2]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {x : ι → k} {y : κ → k}

theorem weight_eq (x : ι → k) (i : ι) : weight x i = lagWt x i := by
  simp only [weight, lagWt, CharTwo.sub_eq_add, prod_inv_distrib]

theorem power (hx : Function.Injective x) (b : ℕ) (hb : b < Fintype.card ι) :
    ∑ i, weight x i * x i ^ b = if b+1 = Fintype.card ι then 1 else 0 := by
  let e := (Fintype.equivFin ι).symm
  rw [← e.sum_comp]
  simp_rw [weight_eq, ← lagWt_reindex e x, lagWt_eq_lagrangeWeight]
  exact SixColumn.wtMoment (hx.comp e.injective) b hb

theorem scalar_test (hx : Function.Injective x) (v : ι → k)
    {h : ℕ} (hh : h ≤ Fintype.card ι) :
    (∀ b < Fintype.card ι - h, ∑ i, weight x i * x i ^ b * v i = 0) ↔
    ∃! P : k[X], P.degree < ↑h ∧ ∀ i, P.eval (x i) = v i := by
  simp_rw [weight_eq]
  rw [EvenStage.Positive.Filtration.moment_iff hx, Nat.sub_sub_self hh]
  refine ⟨?_, fun e => e.exists⟩
  rintro ⟨P,hP,hv⟩
  refine ⟨P,⟨hP,hv⟩,?_⟩
  rintro Q ⟨hQ,hq⟩
  have le : (h : WithBot ℕ) ≤ ↑(univ : Finset ι).card := by
    simpa using hh
  exact Polynomial.eq_of_degrees_lt_of_eval_index_eq univ hx.injOn
    (hQ.trans_le le) (hP.trans_le le) fun i _ => (hq i).trans (hv i).symm

/-- Finite dimensional vector data in basis coordinates. -/
theorem vector_test {r : ℕ} (hx : Function.Injective x) (v : ι → Fin r → k)
    {h : ℕ} (hh : h ≤ Fintype.card ι) :
    (∀ b < Fintype.card ι - h, ∑ i, (weight x i * x i ^ b) • v i = 0) ↔
    ∃! P : Fin r → k[X], ∀ t, (P t).degree < ↑h ∧ ∀ i, (P t).eval (x i) = v i t := by
  constructor
  · intro hz
    have aux (t : Fin r) := (scalar_test hx (fun i => v i t) hh).mp
      (fun b hb => by simpa [Finset.sum_apply] using congrFun (hz b hb) t)
    choose P hp using fun t => (aux t).exists
    exact ⟨P,hp,fun Q hQ => funext fun t => (aux t).unique (hQ t) (hp t)⟩
  · rintro ⟨P,hP,_⟩ b hb
    funext t
    have hv := (EvenStage.Positive.Filtration.moment_iff hx (fun i => v i t)
      (Fintype.card ι - h)).mpr (by rw [Nat.sub_sub_self hh]; exact ⟨P t,hP t⟩)
    simpa [Finset.sum_apply, weight_eq] using hv b hb

theorem double_power (hx : Function.Injective x) (hy : Function.Injective y)
    {b c : ℕ} (h : b+c < Fintype.card ι + Fintype.card κ - 2) :
    (∑ i, weight x i * x i ^ b) * (∑ j, weight y j * y j ^ c) = 0 := by
  by_cases hb : b+1 < Fintype.card ι
  · rw [power hx b (by omega), if_neg (by omega), zero_mul]
  · rw [power hy c (by omega), if_neg (by omega), mul_zero]

/-- Finite monomial expansion of any polynomial below the total-degree threshold. -/
theorem double_sum (hx : Function.Injective x) (hy : Function.Injective y)
    (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → k)
    (h : ∀ e ∈ S, e.1 + e.2 < Fintype.card ι + Fintype.card κ - 2) :
    ∑ i, ∑ j, weight x i * weight y j *
      (∑ e ∈ S, c e * x i ^ e.1 * y j ^ e.2) = 0 := by
  simp only [mul_sum]
  rw [show (∑ i, ∑ j, ∑ e ∈ S, weight x i * weight y j * (c e * x i ^ e.1 * y j ^ e.2)) =
    ∑ e ∈ S, c e * ((∑ i, weight x i * x i ^ e.1) * (∑ j, weight y j * y j ^ e.2)) by
      simp_rw [sum_comm (s := univ) (t := S)]
      simp only [sum_mul]
      simp only [mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring]
  exact sum_eq_zero fun e he => by rw [double_power hx hy (h e he), mul_zero]

#print axioms double_sum
#print axioms power
#print axioms vector_test
#print axioms double_power
end
end Harborth.Even47
