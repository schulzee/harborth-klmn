import ThreeOdd47TransferCompletion

/-! Completion recurrence on representatives with both y and t at most b. -/
namespace Harborth.ThreeOdd47.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b i j : ℕ} {G : B1 a b 1} {S : System a b} {H : Lift G S ∨ Central G S}
variable {f g : Poly a b}

theorem py_xi (k : ℕ) (f : Poly a b) : py k (xi * f) = xi * py k f := by
  induction f using by_mono with
  | h =>
    rw [show (xi : Poly a b) = mono 1 0 0 0 + mono 0 0 1 0 by simp [xi,mono]]
    simp only [add_mul,mono_mul,py,map_add,onMono_apply,zero_add]
  | z => simp
  | add _ _ i j => rw [mul_add,map_add,i,j,map_add,mul_add]
  | scale _ _ i => rw [mul_smul_comm,map_smul,i,map_smul,mul_smul_comm]

theorem py_rho (k : ℕ) (f : Poly a b) : py k (rho f) = rho (py k f) := by
  induction f using by_mono with
  | h => simp only [rho_mono,py,onMono_apply]
  | z => simp
  | add _ _ i j => simp only [map_add,i,j]
  | scale _ _ i => simp only [map_smul,i]

theorem py_y (k : ℕ) (f : Poly a b) : py k (X 1 * f) = py k (X 3 * f) := by
  have h := py_eta k f
  rw [eta,add_mul,map_add,CharTwo.add_eq_zero] at h
  exact h

theorem py_rev_y (k : ℕ) (f : Poly a b) :
    py k (X 1 * rev f) = rho (py k (X 1 * f)) := by
  rw [py_y,show X 3 * rev f = rev (X 1 * f) by simp [rev,flip],
    ← py_base k (rev _),py_rev,py_rho,py_base]

theorem totalY_step (H : Lift G S ∨ Central G S) (k i : ℕ) :
    py k (totalY S i) = py k (totalD S i) + xi * py k (totalY S (i+1)) := by
  rw [← py_xi,← map_add]
  apply CharTwo.add_eq_zero.mp
  rw [← map_add]
  let z := X 2 * (X 1 * next S.A i + X 3 * next S.B i)
  have e : totalY S i + (totalD S i + xi * totalY S (i+1)) = eta * z := by
    unfold totalY totalD z
    rw [step (stopA H) i,step (stopB H) i,shift_next (stopA H),shift_next (stopB H)]
    unfold xi theta v eta
    ring_nf
    simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]
  rw [e,py_eta]

def alt (f : Poly a b) := f + rho f
def patch (H : Lift G S ∨ Central G S) (i : ℕ) :=
  py b (X 1 * term H i) + alt (py b (totalY S i))

theorem patch_zero (H : Lift G S ∨ Central G S) : patch H 0 = 0 := by
  have m : py b (X 1 * py 0 S.J) = py b (X 1 * S.J) := by
    obtain ⟨q,hq⟩ := py_dvd S.J
    apply CharTwo.add_eq_zero.mp
    rw [add_comm,← map_add,← mul_add,hq,mul_left_comm,py_eta]
  have k : py b (totalY S 0) = py b (X 1 * S.r 0) := by
    rw [totalY,System.r,shift_zero,shift_zero,mul_add,map_add,map_add,py_y _ (S.B.r 0)]
  rw [patch,term_zero,m,k,System.J,mul_add,map_add,py_rev_y,alt,CharTwo.add_self_eq_zero]

theorem patch_step (v : Valid H i) :
    xi * patch H (i+1) = patch H i + alt (py b (totalD S i)) := by
  unfold patch alt
  rw [v.eq,mul_left_comm (X 1),py_xi,totalY_step H b i,map_add,map_mul rho,rho_xi]
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]
  <;> ring

#print axioms patch_step

end
end Harborth.ThreeOdd47.Slot.First
