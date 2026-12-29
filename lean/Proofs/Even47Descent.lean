import Even47Restart
import Even47Proof
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

def Completed (D : B1 a d) (J : Slot a d) :=
  ∃ U, Tower J U ∧ Prior D J U (level a d+1) ∧ ∀ b p t, J b p t p = 0

structure Ready (D : B1 a d) (ha : 0 < a) (i : ℕ) (J : Slot a d) : Prop where
  original : wSlot a d ^ i * J ∈ W D ha
  shape : Shape i J
  sym : rev J = J
  alt : AltRows J
  vanish : Vanish D J
  history : i = 0 ∨ Completed D (wSlot a d * J)

theorem ready_start (h : J ∈ W D ha) (sym : rev J = J)
    (alt : ∀ b p, J b p b p = 0) (v : Vanish D J) : Ready D ha 0 J := by
  refine ⟨by simpa using h,first_shape h,sym,⟨?_,fun p b => alt b p⟩,v,.inl rfl⟩
  intro r b t
  exact congrFun (congrFun (congrFun (congrFun sym t) r) b) r

theorem Ready.advance (dd : 2 ≤ d) (h : Ready D ha i J) (done : Completed D J) :
    ∃ Q, J = wSlot a d * Q ∧ Ready D ha (i+1) Q := by
  obtain ⟨U,tw,pr,z⟩ := done
  obtain ⟨Q,sh,e,sy,v⟩ := h.shape.division z h.sym h.vanish
  have t : ∀ r b q, slices U 0 r b q = 0 := by
    intro r b q; rw [slices,tw.start];exact z b r q
  refine ⟨Q,e,?_,sh,sy,restart_alt dd sh sy v e pr.1 t,v,.inr ?_⟩
  · rw [pow_succ,mul_assoc,← e]
    exact h.original
  · rw [← e]; exact ⟨U,tw,pr,z⟩

theorem alternating_of_stages (dd : 2 ≤ d)
    (step : ∀ i J, Ready D ha i J → Completed D J) : AlternatingKernel D ha := by
  intro J h v sy alt
  have chain (n : ℕ) : ∃ Q, J = wSlot a d ^ n * Q ∧ Ready D ha n Q := by
    induction n with
    | zero => exact ⟨J,by simp,ready_start h sy alt v⟩
    | succ n ih =>
      obtain ⟨P,e,g⟩ := ih
      obtain ⟨Q,f,l⟩ := g.advance dd (step n P g)
      exact ⟨Q,by rw [e,f,pow_succ,mul_assoc],l⟩
  obtain ⟨Q,e,g⟩ := chain (2*a)
  have z : Q = 0 := by
    rw [← restore g.shape.box]
    apply sum_eq_zero
    intro f hf
    have h0 := mem_terms.mp hf
    unfold totalBox at h0; omega
  rw [e,z,mul_zero]

#print axioms alternating_of_stages
end
end Harborth.Even47.Ordered
