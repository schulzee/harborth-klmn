import Even47StripTestShort
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Cube Limits
noncomputable section
variable {a d c t : ℕ} {D : B1 a d}
set_option maxHeartbeats 1200000

abbrev SlotFn (a d : ℕ) := A d → A a → A d → A a → K a d

theorem via_sum {I : Type} [Fintype I] (D : B1 a d) (J : I → SlotFn a d) :
    viaSum D (fun i p q r => ∑ z, J z i p q r) = ∑ z, viaSum D (J z) := by
  simp only [viaSum,mul_sum]
  simp_rw [sum_comm (α:=I) (γ:=A d),sum_comm (α:=I) (γ:=A a)]
  simp_rw [sum_comm (α:=I) (γ:=A d),sum_comm (α:=I) (γ:=A a)]

theorem via_sum_zero {I : Type} [Fintype I] {J : I → SlotFn a d}
    (h : ∀ z, viaSum D (J z) = 0) :
    viaSum D (fun i p q r => ∑ z, J z i p q r) = 0 := by
  rw [via_sum]; exact sum_eq_zero fun z _ => h z

theorem via_scale_zero {J : SlotFn a d} (x : K a d) (h : viaSum D J = 0) :
    viaSum D (fun i p q r => x * J i p q r) = 0 := by
  rw [← mul_zero x,← h]
  simp only [viaSum,mul_sum]
  apply sum_congr rfl; intro p _
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro q _
  ring

theorem expand_col (ha : 0 < a) (g : col D t) (J x y v : SlotFn a d)
    (h : ∀ m : Fin (d-(t+4)), ∀ b : Fin (a-4), ∀ k : Fin (a-(t+4)),
      viaSum D (fun i p q r => J i p q r *
        (y i p q r ^ k.val * x i p q r ^ b.val * v i p q r ^ m.val)) = 0) :
    viaSum D (fun i p q r => J i p q r *
      colVal ha g (x i p q r) (y i p q r) (v i p q r)) = 0 := by
  simp only [colVal,mul_sum]
  apply via_sum_zero; intro m
  apply via_sum_zero; intro b
  apply via_sum_zero; intro k
  refine Eq.trans (congrArg (viaSum D) ?_) (via_scale_zero (dc ha g m b.val k.val) (h m b k))
  funext i p q r
  ring

theorem expand_row (ha : 0 < a) (g : row D t) (J x y v : SlotFn a d)
    (h : ∀ k : Fin (a-(t+4)), ∀ b : Fin (d-4), ∀ m : Fin (d-(t+4)),
      viaSum D (fun i p q r => J i p q r *
        (v i p q r ^ m.val * x i p q r ^ b.val * y i p q r ^ k.val)) = 0) :
    viaSum D (fun i p q r => J i p q r *
      rowVal ha g (x i p q r) (y i p q r) (v i p q r)) = 0 := by
  simp only [rowVal,mul_sum]
  apply via_sum_zero; intro k
  apply via_sum_zero; intro b
  apply via_sum_zero; intro m
  refine Eq.trans (congrArg (viaSum D) ?_) (via_scale_zero (br ha g k b.val m.val) (h k b m))
  funext i p q r
  ring

#print axioms expand_col
#print axioms expand_row
end
end Harborth.Even47.Ordered
