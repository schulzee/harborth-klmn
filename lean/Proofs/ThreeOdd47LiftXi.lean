import ThreeOdd47Link
import ThreeOdd47Vander
namespace Harborth.ThreeOdd47.Mixed
open Harborth.Even47 (F weight)
open Finset Polynomial Harborth.EvenStage.Positive.Filtration
noncomputable section
variable {a d j n t v l m : ℕ}
abbrev PolyBox (l m a d : ℕ) := Box l m (a+d+1) → (K a d)[X]

theorem force (hv : 0 < v) (nodes : O v → T a d) (hn : Function.Injective nodes) (hk : 3 ≤ a+d+1)
    (W : ℕ → O v → K a d)
    (h₁ : ∀ h < a+d+1, ∀ i, W h i = lam (nodes i)^h * W 0 i)
    (h₂ : ∀ h < a+d+1, ∀ e < v, ∑ i, weight (fun r => node (.inl (nodes r))) i *
       node (.inl (nodes i))^e * W h i = 0) :
    ∀ h < a+d+1, ∀ i, W h i = 0 := by
  let x (i) := node (.inl (nodes i))
  have hx : Function.Injective x := (independent a d).injective.comp (Sum.inl_injective.comp hn)
  have h := distinguish hv hk nodes hn (fun i => weight x i * W 0 i) (by
    intro e h
    rw [← h₂ h.val h.isLt e.val e.isLt]
    refine sum_congr rfl fun i _ => ?_
    rw [h₁ h.val h.isLt]
    unfold x
    ring)
  intro b hb i
  have z := (mul_eq_zero.mp (show weight x i * W 0 i = 0 from congrFun h i)).resolve_left
    (Even47.Ordered.weight_nonzero hx i)
  rw [h₁ b hb,z,mul_zero]

theorem row_low (f : Coef l m a d (K a d)) (p : O a) (r : T a d) {i0 : ℕ} (hl : i0 < 2*d+1-m) :
    ∑ q, weight y q * y q ^ i0 * value (RingHom.id _) f p q r = 0 := by
  simp only [value,RingHom.id_apply,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  have z := low_power (yin (a:=a) (h:=d)) (m:=i0+i.2.1.val) (by simp [O];omega)
  rw [← zero_mul (f i*x (h:=d) p^i.1.val*lam r^i.2.2.val),← z,sum_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [pow_add]
  ring

theorem col_low (f : Coef l m a d (K a d)) (q : O d) (r : T a d) {i0 : ℕ} (hl : i0 < 2*a+1-l) :
    ∑ p, weight x p * x p ^ i0 * value (RingHom.id _) f p q r = 0 := by
  simp only [value,RingHom.id_apply,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  have z := low_power (xin (a:=a) (h:=d)) (m:=i0+i.1.val) (by simp [O];omega)
  rw [← zero_mul (f i*y (a:=a) q^i.2.1.val*lam r^i.2.2.val),← z,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [pow_add]
  ring

variable (B : B1 a d n) (b : Fin n) (u : Fin n → K a d)
theorem xi_sum {I : Type} [Fintype I] (w : I → K a d)
    (z : T a d) (e h : ℕ) (V : I → Fin n → T a d → K a d) :
    ∑ i, w i * xi B b u z e h (V i) =
      xi B b u z e h (fun c r => ∑ i, w i * V i c r) := by
  simp only [xi,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem xi_row (f : PolyBox l m a d) (p : O a) (z : T a d) (e h : ℕ)
    {i0 : ℕ} (hl : i0 < 2*d+1-m) :
    ∑ q, weight y q * y q ^ i0 * xi B b u z e h (corner u f p q) = 0 := by
  rw [xi_sum B b u (fun q => weight y q * y q ^ i0) z e h (corner u f p)]
  simp only [xi,corner,row_low _ _ _ hl,mul_zero,sum_const_zero]

theorem xi_col (f : PolyBox l m a d) (q : O d) (z : T a d) (e h : ℕ)
    {i0 : ℕ} (hl : i0 < 2*a+1-l) :
    ∑ p, weight x p * x p ^ i0 * xi B b u z e h (corner u f p q) = 0 := by
  rw [xi_sum B b u (fun p => weight x p * x p ^ i0) z e h (fun p => corner u f p q)]
  simp only [xi,corner,col_low _ _ _ hl,mul_zero,sum_const_zero]

#print axioms force
#print axioms xi_row
#print axioms xi_col
end
end Harborth.ThreeOdd47.Mixed

