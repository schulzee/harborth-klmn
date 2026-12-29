import Even47StepRec
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

variable {U : ℕ → Slot a d}

theorem zero_rec (g : Shape i J) (v : Vanish D J) (sym : rev J = J)
    (tower : Tower J U) {p q α β : ℕ}
    (hp : p+q+3 ≤ 2*d) (hh : α+β+2 ≤ 2*a)
    (hpβ : p+β+2 ≤ a+d) (hqα : q+α+2 ≤ a+d) :
    Compare.Z D s u (slices U) (α+β) 0 (p+1) q +
    Compare.Z D s u (slices U) (α+β) 0 p (q+1) =
    H D (stepTest J p q α β) + H D (stepTest J q p β α) := by
  have hB : ∀ r b t, slices U 0 r b t = J b r t r := by
    intro r b t;rw [slices,tower.start]
  rw [step_R v hB,step_split D g hp hh hpβ hqα]
  have e : rev (stepTest J p q α β) = rev (zSlot a d) * rev J * rev (mono ⟨p,α,q,β⟩) := rfl
  rw [e,sym]
  apply congrArg (_ + ·)
  apply congrArg (H D)
  funext b r t l
  simp only [stepTest,zSlot,rev,Pi.mul_apply,mono]
  ring

#print axioms zero_rec
end
end Harborth.Even47.Ordered
