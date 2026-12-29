import TwoEven47Mask
namespace Harborth.TwoEven47
open Even47 Finset Harborth.BasePaper.Pencil
noncomputable section
variable {a d n j : ℕ}
theorem mask_sum (B : Table a d n) (b c : Fin n) (t : T a d)
    (X : A a → K a d) (Y : A d → K a d) (Z : T a d → K a d)
    (hx : ∑ p, X p = 0) (hy : ∑ q, Y q = 0) (hz : ∑ r, Z r = 0) :
    ∑ p, ∑ q, ∑ r, X p * Y q * Z r * changeBit B b c (.inl (p,q)) r = 0 := by
  conv_lhs =>
    enter [2,p,2,q,2,r,2]
    rw [mask_change B b c p q r t]
  simp only [mul_add,sum_add_distrib]
  have h₁ (p : A a) (q : A d) :
      ∑ r, X p * Y q * Z r * changeBit B b c (.inl (p,q)) t = 0 := by
    rw [← sum_mul,← mul_sum,hz,mul_zero,zero_mul]
  have h₂ (p : A a) : ∑ q, ∑ r, X p * Y q * Z r * changeStar B b c (.inl p) r t = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro r _
    rw [← sum_mul,← sum_mul,← mul_sum,hy,mul_zero,zero_mul,zero_mul]
  simp only [h₁,h₂,sum_const_zero,zero_add]
  rw [sum_comm]
  apply sum_eq_zero
  intro q _
  rw [sum_comm]
  apply sum_eq_zero
  intro r _
  rw [← sum_mul,← sum_mul,← sum_mul,hx,zero_mul,zero_mul,zero_mul]

theorem low_power {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → K a d}
    (hx : Function.Injective x) {m : ℕ} (hm : m+1 < Fintype.card ι) :
    ∑ i, weight x i * x i ^ m = 0 := by
  rw [power hx m (by omega),if_neg hm.ne]

set_option maxHeartbeats 700000 in
theorem hub_moments (B : Table a d n) (b c : Fin n) :
    Even47.moments (grid c B) j = Even47.moments (grid b B) j := by
  ext h i
  let X (p : A a) := weight (s (d:=d)) p * s p ^ (h.1.val+i.1.val)
  let Y (q : A d) := weight (u (a:=a)) q * u q ^ (h.2.1.val+i.2.1.val)
  let Z (r : T a d) := weight lam r * lam r ^ (h.2.2.val+i.2.2.val)
  have hx : ∑ p, X p = 0 :=
    low_power (node_injective.comp (Sum.inl_injective.comp Sum.inl_injective))
      (m:=h.1.val+i.1.val) (by simp [A]; omega)
  have hy : ∑ q, Y q = 0 :=
    low_power (node_injective.comp (Sum.inl_injective.comp Sum.inr_injective))
      (m:=h.2.1.val+i.2.1.val) (by simp [A]; omega)
  have hz : ∑ r, Z r = 0 :=
    low_power (node_injective.comp Sum.inr_injective)
      (m:=h.2.2.val+i.2.2.val) (by simp [A,T]; omega)
  let t : T a d := .inl ⟨0,by have hh := i.1.isLt; omega⟩
  rw [← sub_eq_zero,CharTwo.sub_eq_add]
  refine Eq.trans ?_ (mask_sum B b c t X Y Z hx hy hz)
  simp only [Even47.moments,Matrix.of_apply,← sum_add_distrib]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
  simp only [grid,embed,Sum.elim_inl,Sum.elim_inr,changeBit,entry,X,Y,Z]
  ring

#print axioms hub_moments
end
end Harborth.TwoEven47
