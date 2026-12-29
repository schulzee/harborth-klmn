import Even47MatchColumn
import Even47MatchRows
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Limits
noncomputable section
variable {a d c t i j α β : ℕ} {D : B1 a d} {ha : 0 < a} {X : Slot a d}
set_option maxHeartbeats 1300000
def targetP (α β : ℕ) (f : col D c) (g : row D t) (p : A a) (i : A d) : Path.Grid (K a d) a d :=
  fun r q => weight (s (d:=d)) r * weight (u (a:=a)) q *
    gridValue f.val (s p) r q * gridValue g.val (u i) r q * u q ^ β * s r ^ α

theorem target_powers_cycle (hα : α ≤ c+t) (hβ : β ≤ c+t) (f : col D c) (g : row D t) (p : A a) (i : A d) :
    Path.cycle (targetP α β f g p i) := by
  constructor
  · intro r
    simp only [targetP,gridValue,mul_sum,sum_mul]
    rw [sum_comm]; apply sum_eq_zero; intro z _
    rw [sum_comm]; apply sum_eq_zero; intro b _
    rw [sum_comm]; apply sum_eq_zero; intro y _
    rw [sum_comm]; apply sum_eq_zero; intro e _
    have h := free (u_injective (a:=a) (d:=d)) (m:=z.2.val+y.2.val+β) (by omega)
    rw [← mul_zero (weight (s (d:=d)) r *
      (s r ^ y.1.val * s p ^ e.val * f.val (y,e)) *
      (s r ^ z.1.val * u i ^ b.val * g.val (z,b)) * s r ^ α),← h,mul_sum]
    apply sum_congr rfl; intro q _
    simp only [pow_add]; ring
  · intro q
    simp only [targetP,gridValue,mul_sum,sum_mul]
    rw [sum_comm]; apply sum_eq_zero; intro z _
    rw [sum_comm]; apply sum_eq_zero; intro b _
    rw [sum_comm]; apply sum_eq_zero; intro y _
    rw [sum_comm]; apply sum_eq_zero; intro e _
    have h := free (s_injective (a:=a) (d:=d)) (m:=z.1.val+y.1.val+α) (by omega)
    rw [← mul_zero (weight (u (a:=a)) q *
      (u q ^ y.2.val * s p ^ e.val * f.val (y,e)) *
      (u q ^ z.2.val * u i ^ b.val * g.val (z,b)) * u q ^ β),← h,mul_sum]
    apply sum_congr rfl; intro r _
    simp only [pow_add]; ring

#print axioms target_powers_cycle

/-- The second slot is cyclic. L7.6 removes the mixed product even with
an arbitrary multiplier on the first edge. -/
theorem col_row_powers (hα : α ≤ c+t) (hβ : β ≤ c+t) (ha : 2 ≤ a) (hd : 2 ≤ d) (f : col D c) (g : row D t)
    (src : A d → A a → K a d) :
    viaSum D (fun i p q r => gridValue f.val (s p) r q * gridValue g.val (u i) r q *
      src i p * u q ^ β * s r ^ α) = 0 := by
  have h := mixed_source ha hd f g src hα hβ
  refine Eq.trans ?_ h
  apply sum_congr rfl; intro p _
  apply sum_congr rfl; intro i _
  have e := congrArg (fun z => weight (s (d:=d)) p * weight (u (a:=a)) i * src i p * z)
    (Path.replace D p i (target_powers_cycle hα hβ f g p i)).symm
  simp only [Path.applyGrid,targetP,mul_sum] at e
  convert e using 1 <;> apply sum_congr rfl <;> intro r _ <;> apply sum_congr rfl <;> intro q _ <;> ring

#print axioms col_row_powers
end
end Harborth.Even47.Ordered
