import TwoEven47Link
import TwoEven47Vander
namespace Harborth.TwoEven47
open Even47 Even47.Cube Finset Polynomial Harborth.EvenStage.Positive.Filtration
noncomputable section
variable {a d j n t v : ℕ}
abbrev PolyBox (a d j : ℕ) := Box a d j → (K a d)[X]

theorem force (nodes : A v → T a d) (hn : Function.Injective nodes) (hk : 2 ≤ a+d)
    (W : ℕ → A v → K a d)
    (h₁ : ∀ h < a+d, ∀ i, W h i = lam (nodes i)^h * W 0 i)
    (h₂ : ∀ h < a+d, ∀ e < v, ∑ i, weight (fun r => node (.inl (nodes r))) i *
       node (.inl (nodes i))^e * W h i = 0) :
    ∀ h < a+d, ∀ i, W h i = 0 := by
  let x (i) := node (.inl (nodes i))
  have hx : Function.Injective x := node_injective.comp (Sum.inl_injective.comp hn)
  have h := distinguish hk nodes hn (fun i => weight x i * W 0 i) (by
    intro e h
    rw [← h₂ h.val h.isLt e.val e.isLt]
    refine sum_congr rfl fun i _ => ?_
    rw [h₁ h.val h.isLt]
    unfold x
    ring)
  intro b hb i
  have z := (mul_eq_zero.mp (show weight x i * W 0 i = 0 from congrFun h i)).resolve_left
    (Ordered.weight_nonzero hx i)
  rw [h₁ b hb,z,mul_zero]

theorem row_low (f : Coef a d j) (p : A a) (r : T a d) {l : ℕ} (hl : l < d+j) :
    ∑ q, weight u q * u q ^ l * value f p q (lam r) = 0 := by
  simp only [value,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  have z := low_power (uy (a:=a) (d:=d)) (m:=l+i.2.1.val) (by simp [A];omega)
  rw [← zero_mul (f i*s p^i.1.val*lam r^i.2.2.val),← z,sum_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [pow_add]
  ring

theorem col_low (f : Coef a d j) (q : A d) (r : T a d) {l : ℕ} (hl : l < a+j) :
    ∑ p, weight s p * s p ^ l * value f p q (lam r) = 0 := by
  simp only [value,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  have z := low_power (sx (a:=a) (d:=d)) (m:=l+i.1.val) (by simp [A];omega)
  rw [← zero_mul (f i*u q^i.2.1.val*lam r^i.2.2.val),← z,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [pow_add]
  ring

variable (B : Table a d n) (b : Fin n) (y : Fin n → K a d)
theorem xi_sum {I : Type} [Fintype I] (w : I → K a d)
    (z : T a d) (e h : ℕ) (V : I → Fin n → T a d → K a d) :
    ∑ i, w i * xi B b y z e h (V i) =
      xi B b y z e h (fun c r => ∑ i, w i * V i c r) := by
  simp only [xi,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem xi_row (f : PolyBox a d j) (p : A a) (z : T a d) (e h : ℕ)
    {l : ℕ} (hl : l < d+j) :
    ∑ q, weight u q * u q ^ l * xi B b y z e h (corner y f p q) = 0 := by
  rw [xi_sum B b y (fun q => weight u q * u q ^ l) z e h (corner y f p)]
  simp only [xi,corner,row_low _ _ _ hl,mul_zero,sum_const_zero]

theorem xi_col (f : PolyBox a d j) (q : A d) (z : T a d) (e h : ℕ)
    {l : ℕ} (hl : l < a+j) :
    ∑ p, weight s p * s p ^ l * xi B b y z e h (corner y f p q) = 0 := by
  rw [xi_sum B b y (fun p => weight s p * s p ^ l) z e h (fun p => corner y f p q)]
  simp only [xi,corner,col_low _ _ _ hl,mul_zero,sum_const_zero]

#print axioms force
#print axioms xi_row
#print axioms xi_col
end
end Harborth.TwoEven47
