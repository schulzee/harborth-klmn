import Even47StageCancel
import Even47KeysStep
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

variable {p h b : ℕ}

def restartTest (Q : Slot a d) (p h b : ℕ) :=
  zSlot a d * Q * mono ⟨p,h+b,p,h⟩

theorem restart_split (D : B1 a d) (g : Shape (i+1) J)
    (hp : p < d) (hh : h < a) (hb : b ≤ 1) :
    R D (restartTest J p h b) =
    H D (restartTest J p h b) + H D (rev (restartTest J p h b)) := by
  let B := R D - (H D + (H D).comp (flipMap a d))
  apply sub_eq_zero.mp
  change B (zSlot a d * J * mono ⟨p,h+b,p,h⟩) = 0
  have hg := g.tight
  clear g
  induction hg using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨e,he,rfl⟩ := he
    let f : ℕ → Powers := fun t => ⟨e.u+p+t,e.s+(h+b),e.v+p+(1-t),e.y+h⟩
    have hz (t : ℕ) (ht : t ≤ 1) : B (mono (f t)) = 0 := by
      apply sub_eq_zero.mpr
      apply mon_split
      apply threshold <;> unfold stageBox totalBox at he <;> simp only [f] <;> omega
    have eq : zSlot a d * mono e * mono ⟨p,h+b,p,h⟩ = mono (f 0) + mono (f 1) := by
      funext j l q r
      simp only [f,zSlot,Pi.mul_apply,Pi.add_apply,mono,pow_add,Nat.sub_zero,
        Nat.sub_self,pow_zero,pow_one]; ring
    rw [eq,map_add,hz 0 (by decide),hz 1 (by decide),add_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add,add_mul,map_add,hx,hy,add_zero]
  | smul c x _ hx => rw [mul_smul_comm,smul_mul_assoc,map_smul,hx,smul_zero]

def zRows (J : Slot a d) : Sequence a d := fun _ r j q => (u j + u q) * J j r q r

theorem restart_R (v : Vanish D J) (p h b : ℕ) :
    Compare.Z D s u (zRows J) (h+b+h) 0 p p = R D (restartTest J p h b) := by
  change _ = slotSum D _
  unfold Compare.Z slotSum
  apply sum_congr rfl; intro l _
  simp only [Compare.row,mul_sum]
  apply sum_congr rfl; intro j _
  symm
  rw [sum_eq_single l]
  · rw [← sum_erase_add _ _ (mem_univ j)]
    simp only [restartTest,Pi.mul_apply,zSlot,CharTwo.add_self_eq_zero,mul_zero,zero_mul,add_zero]
    exact sum_congr rfl fun _ _ => by simp only [mono,zRows,pow_add]; ring
  · intro r _ hr
    apply sum_eq_zero
    intro q _
    by_cases hq : j = q
    · subst q; simp [restartTest,zSlot,CharTwo.add_self_eq_zero]
    have bits : ∀ z : F, z = 0 ∨ z = 1 := by decide
    rcases bits (D.R (.inl (l,j)) (.inl (r,q))) with z|z
    · simp [entry,z]
    · simp [restartTest,v j l q r hr.symm hq z]
  · simp

#print axioms restart_split
#print axioms restart_R
end
end Harborth.Even47.Ordered
