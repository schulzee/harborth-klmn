import SpokeBalanceMono
namespace Harborth.BasePaper.Spoke
open Pencil Harborth.ParallelSmallOdd Finset
noncomputable section
variable {a d h : ℕ} {K : Type} [Field K] [CharP K 2]
variable (G : Grid K (2*a+1) (2*d)) (q : Index a d h) (bx by' b : ℕ)

lemma coupled_mono (hq : h+b < q.k) (ht : ∀ j, G.t j ≠ 0) (i j) :
    coupled G q bx by' b i j =
    (den G.s i)⁻¹ * (den G.t j)⁻¹ *
    G.t j ^ (bx + (min q.j d - (q.k-h))) * G.s i ^ (by' + (q.j-d)) *
    (G.t j + G.s i) ^ (q.k-h-b-1) := by
  have z := sum_ne G i j
  have z' : (G.t j + G.s i)^(q.k-h) =
      (G.t j + G.s i)^(q.k-h-b-1) * (G.t j + G.s i)^b * (G.t j + G.s i) := by
    rw [← pow_add,← pow_succ,show q.k-h-b-1+b+1 = q.k-h by omega]
  rw [coupled,gg_mono q (by omega) (ht j) z,z',Grid.base,pow_add,pow_add]
  field_simp

lemma coupled_row (hx : bx < d+b) (_hy : by' ≤ a+b)
    (hq : h+b < q.k) (ht : ∀ j, G.t j ≠ 0) (i) :
    ∑ j, coupled G q bx by' b i j = 0 := by
  have m := mixed_moment G.t G.ht (G.s i) (bx + (min q.j d - (q.k-h))) (q.k-h-b-1)
    (by have := q.hk; omega)
  rw [← mul_zero ((den G.s i)⁻¹ * G.s i ^ (by' + (q.j-d))),← m,mul_sum]
  exact sum_congr rfl fun j _ => by rw [coupled_mono G q bx by' b hq ht]; ring

lemma coupled_col (_hx : bx < d+b) (hy : by' ≤ a+b)
    (hq : h+b < q.k) (ht : ∀ j, G.t j ≠ 0) (j) :
    ∑ i, coupled G q bx by' b i j = 0 := by
  have m := mixed_moment G.s G.hs (G.t j) (by' + (q.j-d)) (q.k-h-b-1)
    (by have := q.hk; omega)
  rw [← mul_zero ((den G.t j)⁻¹ * G.t j ^ (bx + (min q.j d - (q.k-h)))),← m,mul_sum]
  exact sum_congr rfl fun i _ => by rw [coupled_mono G q bx by' b hq ht]; ring

lemma shifted_row (β e : ℕ) (hd : 0 < d) (hb : β < a+d) (hq : h+e < q.k)
    (ht : ∀ j, G.t j ≠ 0) (i) : ∑ j, shifted G q β e i j = 0 := by
  simp_rw [shift_coupled]
  exact coupled_row G q _ _ e (by omega) (by omega) hq ht i

lemma shifted_col (β e : ℕ) (hd : 0 < d) (hb : β < a+d) (hq : h+e < q.k)
    (ht : ∀ j, G.t j ≠ 0) (j) : ∑ i, shifted G q β e i j = 0 := by
  simp_rw [shift_coupled]
  exact coupled_col G q _ _ e (by omega) (by omega) hq ht j

#print axioms shifted_eq
#print axioms coupled_row
#print axioms coupled_col
#print axioms shifted_row
#print axioms shifted_col
end
end Harborth.BasePaper.Spoke
