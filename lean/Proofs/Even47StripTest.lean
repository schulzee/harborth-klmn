import Even47MixedTests
import Even47Pair

namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Cube Limits
noncomputable section
variable {a d c t : ℕ} {D : B1 a d}
set_option maxHeartbeats 1200000

theorem s_injective : Function.Injective (s (a:=a) (d:=d)) :=
  node_injective.comp (Sum.inl_injective.comp Sum.inl_injective)

theorem u_injective : Function.Injective (u (a:=a) (d:=d)) :=
  node_injective.comp (Sum.inl_injective.comp Sum.inr_injective)

theorem free {k : Type} [Field k] [CharP k 2] {n m : ℕ} {x : A n → k}
    (hx : Function.Injective x) (h : m+2 ≤ 2*n) : ∑ i, weight x i * x i ^ m = 0 := by
  have hc : Fintype.card (A n) = 2*n := Fintype.card_fin _
  rw [power hx m (by omega),if_neg (by omega)]

def viaSum (D : B1 a d) (J : A d → A a → A d → A a → K a d) :=
  ∑ p, ∑ i, ∑ r, ∑ q, weight (s (d:=d)) p * weight (u (a:=a)) i *
    weight (s (d:=d)) r * weight (u (a:=a)) q * Path.via D p i r q * J i p q r

def target (f : col D c) (g : row D t) (p : A a) (i : A d) : Path.Grid (K a d) a d :=
  fun r q => weight (s (d:=d)) r * weight (u (a:=a)) q *
    gridValue f.val (s p) r q * gridValue g.val (u i) r q

theorem target_cycle (f : col D c) (g : row D t) (p : A a) (i : A d) :
    Path.cycle (target f g p i) := by
  constructor
  · intro r
    simp only [target,gridValue,mul_sum,sum_mul]
    rw [sum_comm]; apply sum_eq_zero; intro z _
    rw [sum_comm]; apply sum_eq_zero; intro b _
    rw [sum_comm]; apply sum_eq_zero; intro y _
    rw [sum_comm]; apply sum_eq_zero; intro e _
    have h := free (u_injective (a:=a) (d:=d)) (m:=z.2.val+y.2.val) (by omega)
    rw [← mul_zero (weight (s (d:=d)) r *
      (s r ^ y.1.val * s p ^ e.val * f.val (y,e)) *
      (s r ^ z.1.val * u i ^ b.val * g.val (z,b))),← h,mul_sum]
    apply sum_congr rfl; intro q _
    rw [pow_add]; ring
  · intro q
    simp only [target,gridValue,mul_sum,sum_mul]
    rw [sum_comm]; apply sum_eq_zero; intro z _
    rw [sum_comm]; apply sum_eq_zero; intro b _
    rw [sum_comm]; apply sum_eq_zero; intro y _
    rw [sum_comm]; apply sum_eq_zero; intro e _
    have h := free (s_injective (a:=a) (d:=d)) (m:=z.1.val+y.1.val) (by omega)
    rw [← mul_zero (weight (u (a:=a)) q *
      (u q ^ y.2.val * s p ^ e.val * f.val (y,e)) *
      (u q ^ z.2.val * u i ^ b.val * g.val (z,b))),← h,mul_sum]
    apply sum_congr rfl; intro r _
    rw [pow_add]; ring

#print axioms target_cycle

/-- The second slot is cyclic. L7.6 removes the mixed product even with
an arbitrary multiplier on the first edge. -/
theorem col_row (ha : 2 ≤ a) (hd : 2 ≤ d) (f : col D c) (g : row D t)
    (src : A d → A a → K a d) :
    viaSum D (fun i p q r => gridValue f.val (s p) r q * gridValue g.val (u i) r q *
      src i p) = 0 := by
  have h := mixed_source ha hd f g src (α:=0) (β:=0) (by omega) (by omega)
  simp only [pow_zero,mul_one] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl; intro p _
  apply sum_congr rfl; intro i _
  have e := congrArg (fun z => weight (s (d:=d)) p * weight (u (a:=a)) i * src i p * z)
    (Path.replace D p i (target_cycle f g p i)).symm
  simp only [Path.applyGrid,target,mul_sum] at e
  convert e using 1 <;> apply sum_congr rfl <;> intro r _ <;> apply sum_congr rfl <;> intro q _ <;> ring

theorem via_add (D : B1 a d) (J L : A d → A a → A d → A a → K a d) :
    viaSum D (fun i p q r => J i p q r + L i p q r) = viaSum D J + viaSum D L := by
  simp only [viaSum,mul_add,sum_add_distrib]

theorem via_free (D : B1 a d) (J : A d → A a → A d → A a → K a d) :
    viaSum D J =
    horizontal D (fun p q r => ∑ i, weight (u (a:=a)) i * J i p q r) +
    vertical D (fun i q r => ∑ p, weight (s (d:=d)) p * J i p q r) := by
  simp only [viaSum,Path.via,mul_add,add_mul,sum_add_distrib,horizontal,vertical,mul_sum]
  apply congrArg₂ (· + ·)
  · simp_rw [sum_comm (γ:=A d) (α:=A a)]
    apply sum_congr rfl; intro p _
    apply sum_congr rfl; intro r _
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro q _
    ring
  · conv_lhs => rw [sum_comm]
    apply sum_congr rfl; intro i _
    conv_rhs =>
      arg 2; ext
      rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl; intro r _
    apply sum_congr rfl; intro p _
    apply sum_congr rfl; intro q _
    ring

#print axioms col_row
#print axioms via_free
end
end Harborth.Even47.Ordered
