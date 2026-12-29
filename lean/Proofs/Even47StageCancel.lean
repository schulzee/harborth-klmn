import Even47StageShape
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

theorem cancel_row (h : J ∈ spanOf (totalBox a d (i+1))) (hz : wSlot a d * J = 0) :
    J = 0 := by
  rw [← restore h]
  apply sum_eq_zero
  intro e _
  suffices decode a d e J = 0 by rw [this,zero_smul]
  by_contra ne
  obtain ⟨p,r,hpr,_⟩ := persist (slice J e.u e.v) (s:=e.s) (y:=e.y) ne
  rw [← raise_slice h,hz] at hpr
  simp [slice] at hpr

theorem sym_div {Q : Slot a d} (h : Q ∈ spanOf (totalBox a d (i+1)))
    (eq : J = wSlot a d * Q) (sym : rev J = J) : rev Q = Q := by
  have g : rev Q ∈ spanOf (totalBox a d (i+1)) := by
    apply rev_span
    refine Submodule.span_le.mpr ?_ h
    rintro _ ⟨e,he,rfl⟩
    apply mon_mem
    simp only [totalBox,Powers.flip] at *
    omega
  apply sub_eq_zero.mp
  apply cancel_row (Submodule.sub_mem _ g h)
  rw [mul_sub,← eq]
  apply sub_eq_zero.mpr
  conv_rhs => rw [← sym,eq]
  funext b p t r
  simp only [wSlot,rev,Pi.mul_apply,add_comm]

theorem vanish_div {Q : Slot a d} (eq : J = wSlot a d * Q) (v : Vanish D J) :
    Vanish D Q := by
  intro b p t r h g e
  have z := v b p t r h g e
  rw [eq] at z
  change (s p + s r) * Q b p t r = 0 at z
  rw [← CharTwo.sub_eq_add] at z
  exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr (s_injective.ne h))

theorem Shape.division (h : Shape i J) (hz : ∀ b p t, J b p t p = 0)
    (sym : rev J = J) (v : Vanish D J) :
    ∃ Q, Shape (i+1) Q ∧ J = wSlot a d * Q ∧ rev Q = Q ∧ Vanish D Q := by
  obtain ⟨Q,g,e⟩ := h.next hz
  exact ⟨Q,g,e,sym_div g.box e sym,vanish_div e v⟩

#print axioms Shape.division
end
end Harborth.Even47.Ordered
