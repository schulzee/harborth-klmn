import Even47KeysDiff
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path
noncomputable section
variable {a d p q e l : ℕ} {D : B1 a d} {J N : Slot a d} {B : Sequence a d}
set_option maxHeartbeats 1100000

def Initial (D : B1 a d) (J : Slot a d) (B : Sequence a d) :=
  ∀ p q e l, p ≤ d → q < d → e ≤ a → l ≤ a → e+l < 2*a →
    Compare.Z D s u B (e+l) 0 p q = H D (J * (mono ⟨p,e,q,l⟩ + mono ⟨q,e,p,l⟩))

def wSlot (a d : ℕ) : Slot a d := fun _ p _ r => s p + s r

theorem initial_base (sq : Compare.square D s u B 0 = H D (sz a d * J * J))
    (hp : p ≤ d) (hq : q < d) (he : e ≤ a) (hl : l < a) :
    Compare.Z D s u B (e+l) 0 p q = H D (J * (mono ⟨p,e,q,l⟩ + mono ⟨q,e,p,l⟩)) := by
  obtain ⟨δ,hδ⟩ := differentiate hp hq he hl
  apply square_inj
  rw [← diff_square hδ,← diff_H hδ,sq]

theorem initial_previous (ha : 0 < a)
    (prev : ∃ C, Initial D (wSlot a d * J) C ∧ ∀ r i t, C 0 r i t = 0)
    (hp : p ≤ d) (hq : q < d) (he : e < a) :
    H D (J * (mono ⟨p,e,q,a⟩ + mono ⟨q,e,p,a⟩)) =
    H D (J * (mono ⟨p,e+1,q,a-1⟩ + mono ⟨q,e+1,p,a-1⟩)) := by
  obtain ⟨C,ini,hC⟩ := prev
  have eq := ini p q e (a-1) hp hq he.le (by omega) (by omega)
  simp only [Compare.Z,Compare.row,hC,mul_zero,sum_const_zero] at eq
  apply sub_eq_zero.mp
  rw [CharTwo.sub_eq_add,← map_add]
  refine Eq.trans (congrArg (H D) ?_) eq.symm
  funext i x y r
  simp only [Pi.mul_apply,Pi.add_apply,wSlot,mono,pow_succ]
  rw [show s (d:=d) r ^ a = s r ^ (a-1) * s r by
    rw [← pow_succ,Nat.sub_add_cancel ha]]
  ring

theorem initial_response (ha : 0 < a) (hJ : J ∈ spanOf (safe a d)) (hN : N ∈ spanOf (safe a d))
    (half : N + rev N = J) (hk : H D (wz a d * J * N) = 0) (hv : Vanish D J)
    (hB : ∀ p i q, B 0 p i q = J i p q p)
    (stage : J ∈ W D ha ∨ ∃ C, Initial D (wSlot a d * J) C ∧ ∀ r i t, C 0 r i t = 0) :
    Initial D J B := by
  intro p q e l hp hq he hl hel
  have sq := zero_square hJ hN half hk hv B hB
  by_cases h : l < a
  · exact initial_base sq hp hq he h
  have ee : e < a := by omega
  rw [show l = a by omega,show e+a = e+1+(a-1) by omega,
    initial_base sq hp hq (show e+1 ≤ a by omega) (show a-1 < a by omega)]
  symm
  exact stage.elim (fun w => response_endpoint w ee hp hq)
    (fun prev => initial_previous ha prev hp hq ee)

theorem initial_zero (aa : 2 ≤ a) (dd : 2 ≤ d) {ha : 0 < a}
    (h : J ∈ W D ha) (sym : rev J = J) (hv : Vanish D J)
    (hB : ∀ p i q, B 0 p i q = J i p q p) : Initial D J B := by
  obtain ⟨T,ht,_,_,eq,test⟩ := initial_half h sym (diag_vanish aa dd h sym hv)
  refine initial_response ha (safe_W h) ?_ eq test hv hB (.inl h)
  apply Submodule.sum_mem; intro e he
  apply Submodule.smul_mem
  obtain ⟨z,hz⟩ := mem_allTerms.mp (ht he)
  have := Support.bounds hz
  apply mon_mem
  unfold safe; omega

#print axioms initial_response
#print axioms initial_zero
end
end Harborth.Even47.Ordered
