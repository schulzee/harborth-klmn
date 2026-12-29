import Even47StageCancel
import Even47KeysStep
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

variable {p q α β : ℕ}

def stepTest (Q : Slot a d) (p q α β : ℕ) :=
  zSlot a d * Q * mono ⟨p,α,q,β⟩

theorem step_split (D : B1 a d) (g : Shape i J)
    (hp : p+q+3 ≤ 2*d) (hh : α+β+2 ≤ 2*a)
    (hpβ : p+β+2 ≤ a+d) (hqα : q+α+2 ≤ a+d) :
    R D (stepTest J p q α β) =
    H D (stepTest J p q α β) + H D (rev (stepTest J p q α β)) := by
  let B := R D - (H D + (H D).comp (flipMap a d))
  apply sub_eq_zero.mp
  change B (zSlot a d * J * mono ⟨p,α,q,β⟩) = 0
  have hg := g.tight
  clear g
  induction hg using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨e,he,rfl⟩ := he
    let f : ℕ → Powers := fun t => ⟨e.u+p+t,e.s+α,e.v+q+(1-t),e.y+β⟩
    have hz (t : ℕ) (ht : t ≤ 1) : B (mono (f t)) = 0 := by
      apply sub_eq_zero.mpr
      apply mon_split
      apply threshold <;> unfold stageBox totalBox at he <;> simp only [f] <;> omega
    have eq : zSlot a d * mono e * mono ⟨p,α,q,β⟩ = mono (f 0) + mono (f 1) := by
      funext j l q r
      simp only [f,zSlot,Pi.mul_apply,Pi.add_apply,mono,pow_add,Nat.sub_zero,
        Nat.sub_self,pow_zero,pow_one]; ring
    rw [eq,map_add,hz 0 (by decide),hz 1 (by decide),add_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add,add_mul,map_add,hx,hy,add_zero]
  | smul c x _ hx => rw [mul_smul_comm,smul_mul_assoc,map_smul,hx,smul_zero]

theorem step_R (v : Vanish D J) {B : Sequence a d}
    (hB : ∀ r b t, B 0 r b t = J b r t r) (p q α β : ℕ) :
    Compare.Z D s u B (α+β) 0 (p+1) q + Compare.Z D s u B (α+β) 0 p (q+1) =
      R D (stepTest J p q α β) := by
  change _ = slotSum D _
  unfold Compare.Z slotSum
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro l _
  simp only [Compare.row,mul_sum,← sum_add_distrib,hB]
  apply sum_congr rfl; intro j _
  symm
  rw [sum_eq_single l]
  · rw [← sum_erase_add _ _ (mem_univ j)]
    simp only [stepTest,Pi.mul_apply,zSlot,CharTwo.add_self_eq_zero,mul_zero,zero_mul,add_zero]
    exact sum_congr rfl fun _ _ => by simp only [mono,pow_add,pow_one]; ring
  · intro r _ hr
    apply sum_eq_zero
    intro q _
    by_cases hq : j = q
    · subst q; simp [stepTest,zSlot,CharTwo.add_self_eq_zero]
    have bits : ∀ z : F, z = 0 ∨ z = 1 := by decide
    rcases bits (D.R (.inl (l,j)) (.inl (r,q))) with z|z
    · simp [entry,z]
    · simp [stepTest,v j l q r hr.symm hq z]
  · simp

#print axioms step_split
#print axioms step_R
end
end Harborth.Even47.Ordered
