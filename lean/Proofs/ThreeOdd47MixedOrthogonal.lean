import ThreeOdd47MixedSamples
import TwoEven47Product

/-! Orthogonality for rectangular sources with complementary outer widths,
including the odd extra column on side B. -/
namespace Harborth.ThreeOdd47.Mixed
open Finset Polynomial Harborth.EvenStage.Positive.Filtration
open Harborth.BasePaper.Pencil (starC)
open Harborth.Even47 (F weight)
open Harborth.TwoEven47 (zero_product)
noncomputable section
variable {Z : Type} [Field Z]

theorem rect_zero {I J : Type} [Fintype I] [Fintype J] [CharP Z 2]
    {n t : ℕ} {u : Fin n → Z} (hu : Function.Injective u) (M : Matrix J I Z)
    {f : I → Polynomial Z} {g : J → Polynomial Z}
    (hf : f ∈ box Z I t) (hg : g ∈ box Z J (n-t)) :
    ∑ c, weight u c * (∑ i, (M.mulVecLin (ev (u c) f)) i * ev (u c) g i) = 0 := by
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  have h := zero_product hu (mem_box.mp hf j) (mem_box.mp hg i)
  rw [← mul_zero (M i j),← h,mul_sum]
  apply sum_congr rfl
  intro c _
  simp only [ev_apply]
  ring

variable {a h n d : ℕ} (φ : K a h →+* Z)

theorem form_eval (B : B1 a h n) (c : Fin n)
    (f : Coef (a+1) h a h Z) (g : Coef a (h+1) a h Z) :
    ∑ i, (((test B c (a+1) h a (h+1)).map φ).mulVecLin f) i * g i =
    ∑ p, ∑ q, ∑ r, term φ B c f p q r * value φ g p q r := by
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

variable [CharP Z 2] (B : B1 a h (2*d+1)) (u : O d → Z)
variable (f : sourceA φ u) (g : sourceB φ u)

theorem form_zero (hu : Function.Injective u) (b : O d) :
    ∑ c, weight u c * ∑ p, ∑ q, ∑ r,
      term φ B c (ev (u c) f.val) p q r * value φ (ev (u c) g.val) p q r = 0 := by
  have hf := (mem_space.mp f.property).1
  have hg := (mem_space.mp g.property).1
  rw [show d+1=2*d+1-d by omega] at hg
  refine Eq.trans ?_ (rect_zero hu ((test B b (a+1) h a (h+1)).map φ) hf hg)
  refine sum_congr rfl fun c _ => ?_
  rw [← form_eval,hub_test B b c (a+1) h a (h+1) (by omega) (by omega)]

theorem sample_ortho (hu : Function.Injective u) (b : O d) :
    ∑ z : ↥(marks B), scale φ u z.val * samples φ B u f.val z * samples φ B u g.val z = 0 := by
  have eq := form_zero φ B u f g hu b
  let v (z : Places a h (2*d+1)) := scale φ u z *
    value φ (ev (u z.1) f.val) z.2.1 z.2.2.1 z.2.2.2 *
    value φ (ev (u z.1) g.val) z.2.1 z.2.2.1 z.2.2.2
  suffices H : ∑ z ∈ marks B, v z = 0 by
    rw [← sum_attach] at H
    exact H
  rw [marks,sum_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  refine Eq.trans ?_ eq
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
    sum_congr rfl fun r _ => ?_
  simp only [v,scale,term,mask]
  by_cases e : r = .inl p
  · subst r
    simp [vanA φ ((mem_space.mp f.property).2 c) p q]
  by_cases z : r = .inr q
  · subst r
    simp [vanB φ ((mem_space.mp g.property).2 c) p q]
  rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide)
      (B.bit (.inl (p,q)) (starC c r)) with k|k
  · simp [k]
  simp only [e,z,k,ne_eq,not_false_eq_true,true_and,if_true,map_one,mul_one]
  ring

#print axioms sample_ortho
end
end Harborth.ThreeOdd47.Mixed
