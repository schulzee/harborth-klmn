import ThreeOdd47TransferTrim
import ThreeOdd47Mask

/-! R96 §10, step 1. Positive-total tests imply the ordinary rectangular tests. -/
namespace Harborth.ThreeOdd47.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

variable {G : B1 a b 1} {S : System a b}

def box (a b i : ℕ) : Pred := fun x y s t =>
  x < a+i ∧ s < a ∧ x+s+3 ≤ 2*a+i ∧ y < b+i ∧ t ≤ b ∧
  y+t+2 ≤ 2*b+i ∧ 1 ≤ y+t

def ordinary (a b i : ℕ) : Pred := fun x y s t =>
  x < a+i ∧ y < b+i ∧ s < a ∧ t < b

def PositiveX (G : B1 a b 1) (S : System a b) : Prop :=
  ∀ i x y s t, box a b i x y s t → M G (xi * S.r i * mono x y s t) = 0
def PositiveY (G : B1 a b 1) (S : System a b) : Prop :=
  ∀ i x y s t, box b a i y x t s → M G (eta * S.r i * mono x y s t) = 0

theorem span_test (h : f ∈ span a b P)
    (k : ∀ x y s t, P x y s t → M G (g * mono x y s t) = 0) :
    M G (g*f) = 0 := by
  induction h using Submodule.span_induction with
  | mem f m => obtain ⟨x,y,s,t,p,rfl⟩ := m; exact k _ _ _ _ p
  | zero => simp
  | add _ _ _ _ i j => rw [mul_add,map_add,i,j,add_zero]
  | smul c _ _ i => rw [mul_smul_comm,map_smul,i,smul_zero]

theorem ordinary_test (H : Lift G S ∨ Central G S)
    (hX : PositiveX G S) (hY : PositiveY G S)
    (i : ℕ) : ∀ f ∈ span a b (ordinary a b i), M G (S.r i * f) = 0 := by
  induction i using backwards S with
  | z i hz => simp [hz]
  | step i ih =>
    intro f hf
    rw [recurs S i,add_mul,map_add,free_target G (span_mul (e_mem H i) hf
      (by unfold ordinary; intros; omega)),zero_add]
    refine span_test hf ?_
    intro x y s t p
    unfold ordinary at p
    have h := ih (mono (x+1) (y+1) s t) (mono_mem (by unfold ordinary; omega))
    have k := hX (i+1) x y s (t+1) (by unfold box; omega)
    have l := hY (i+1) (x+1) y s t (by unfold box; omega)
    have id : v * S.r (i+1) * mono x y s t =
        S.r (i+1) * mono (x+1) (y+1) s t +
        xi * S.r (i+1) * mono x y s (t+1) +
        eta * S.r (i+1) * mono (x+1) y s t := by
      simp only [v,mono,xi,eta,pow_succ]
      ring_nf
      simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]
    rw [id,map_add,map_add,h,k,l,add_zero,add_zero]

#print axioms ordinary_test
end
end Harborth.ThreeOdd47.Slot.Transfer
