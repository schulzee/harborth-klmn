import Harborth.Count.Even.Quotient

/-!
# One grid: lifts for an even grid: Product
Paper: Section `sec:lifts`.
Last result: `form_zero`.
-/

namespace Harborth.EvenGrid
open Common Common.Cube Finset Polynomial Harborth.Lists.Positive.Filtration
noncomputable section
variable {a d n t : ℕ}

theorem zero_product {k : Type} [Field k] [CharP k 2] {y : Fin n → k}
    (hy : Function.Injective y) {f g : k[X]} (hf : f.degree < ↑t) (hg : g.degree < ↑(n-t)) :
    ∑ i, weight y i * f.eval (y i) * g.eval (y i) = 0 := by
  by_cases p : f = 0
  · simp [p]
  by_cases q : g = 0
  · simp [q]
  have hf' := (natDegree_lt_iff_degree_lt p).mpr hf
  have hg' := (natDegree_lt_iff_degree_lt q).mpr hg
  have h : (f*g).degree < ↑(n-1) :=
    (natDegree_lt_iff_degree_lt (mul_ne_zero p q)).mp (by
      rw [natDegree_mul p q]; omega)
  have z := (moment_iff hy (fun i => (f*g).eval (y i)) 1).mpr
    ⟨f*g,by simpa only [Fintype.card_fin] using h,fun _ => rfl⟩ 0 (by decide)
  simpa only [weight_eq,pow_zero,mul_one,eval_mul,mul_assoc] using z

theorem bilinear_zero {I : Type} [Fintype I] {k : Type} [Field k] [CharP k 2]
    {y : Fin n → k} (hy : Function.Injective y) (M : Matrix I I k)
    {f g : I → k[X]} (hf : f ∈ Harborth.Lists.Positive.Filtration.box k I t) (hg : g ∈ Harborth.Lists.Positive.Filtration.box k I (n-t)) :
    ∑ c, weight y c * (∑ i, (M.mulVecLin (ev (y c) f)) i * ev (y c) g i) = 0 := by
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  have h := zero_product hy (Harborth.Lists.Positive.Filtration.mem_box.mp hf j) (Harborth.Lists.Positive.Filtration.mem_box.mp hg i)
  rw [← mul_zero (M i j),← h,mul_sum]
  apply sum_congr rfl
  intro c _
  simp only [ev_apply]
  ring

end
end Harborth.EvenGrid
namespace Harborth.EvenGrid
open Common Common.Cube Finset Polynomial Harborth.Lists.Positive.Filtration
noncomputable section
variable {a d n t : ℕ}
theorem form_eval (G : B1 a d) (f g : Coef a d 0) :
    ∑ i, ((Common.moments G 0).mulVecLin f) i * g i =
    ∑ p, ∑ q, ∑ r, term G f p q r * value g p q (lam r) := by
  simp only [eval_moments,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  unfold value
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem form_zero (B : EvenGrid.Table a d n) (b : Fin n) {y : Fin n → K a d} (hy : Function.Injective y)
    {f g : Box a d 0 → (K a d)[X]} (hf : f ∈ Harborth.Lists.Positive.Filtration.box (K a d) _ t) (hg : g ∈ Harborth.Lists.Positive.Filtration.box (K a d) _ (n-t)) :
    ∑ c, weight y c * ∑ p, ∑ q, ∑ r,
      term (grid c B) (ev (y c) f) p q r * value (ev (y c) g) p q (lam r) = 0 := by
  refine Eq.trans ?_ (bilinear_zero hy (Common.moments (grid b B) 0) hf hg)
  refine sum_congr rfl fun c _ => ?_
  rw [← form_eval,hub_moments B b c]

end
end Harborth.EvenGrid
