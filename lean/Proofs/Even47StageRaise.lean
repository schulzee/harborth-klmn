import Even47StageDecode
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

def slice (J : Slot a d) (x y m n : ℕ) := decode a d ⟨x,m,y,n⟩ J

theorem raise_slice (h : J ∈ spanOf (totalBox a d (i+1))) (x y : ℕ) :
    slice (wSlot a d * J) x y = raiseRow (slice J x y) := by
  classical
  funext m n
  induction h using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨⟨b,p,t,r⟩,he,rfl⟩ := he
    have eq : wSlot a d * mono ⟨b,p,t,r⟩ =
        mono ⟨b,p+1,t,r⟩ + mono ⟨b,p,t,r+1⟩ := by
      funext j l q z
      simp only [wSlot,mono,Pi.mul_apply,Pi.add_apply,pow_succ]
      ring
    simp only [totalBox] at he
    have l : totalBox a d i ⟨b,p+1,t,r⟩ := by simp only [totalBox]; omega
    have v : totalBox a d i ⟨b,p,t,r+1⟩ := by simp only [totalBox]; omega
    have e : totalBox a d i ⟨b,p,t,r⟩ := by simp only [totalBox]; omega
    rw [eq]
    simp only [slice,raiseRow,map_add,decode_total _ _ l,decode_total _ _ v,
      decode_total _ _ e,Powers.mk.injEq]
    cases m <;> cases n <;> simp
  | zero => simp [slice,raiseRow]
  | add j k _ _ hj hk =>
    simp only [mul_add,slice,map_add] at *
    rw [hj,hk]
    simp only [raiseRow,slice,map_add,map_smul,smul_eq_mul]
    split_ifs <;> abel
  | smul c j _ hj =>
    simp only [mul_smul_comm,slice,map_smul,smul_eq_mul] at *
    rw [hj]
    simp only [raiseRow,slice,map_add,map_smul,smul_eq_mul]
    split_ifs <;> ring

#print axioms raise_slice
end
end Harborth.Even47.Ordered
