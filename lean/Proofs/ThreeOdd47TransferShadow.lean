import ThreeOdd47TransferCap

/-! On either reflected product only a scalar functional on the restriction t=y survives. -/
namespace Harborth.ThreeOdd47.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

open Index
variable {G : B1 a b 1} {S : System a b} {i u w : ℕ}

def mark (T : ℕ → ℕ → ℕ → K a b) : Poly a b →ₗ[K a b] K a b :=
  (basisMonomials (Fin 4) (K a b)).constr (K a b) fun m => T (m 0) (m 2) (m 1+m 3)

theorem mark_mono (T : ℕ → ℕ → ℕ → K a b) (x y s t : ℕ) :
    mark T (mono x y s t) = T x s (y+t) := by
  rw [mono_eq]
  have h : (monomial (expo x y s t) 1 : Poly a b) =
      (basisMonomials (Fin 4) (K a b)) (expo x y s t) := by rfl
  rw [h,mark,Module.Basis.constr_basis]
  simp [expo]

theorem mark_py (T : ℕ → ℕ → ℕ → K a b) (f : Poly a b) :
    mark T (py 0 f) = mark T f := by
  induction f using by_mono with
  | h => simp [py,onMono_apply,mark_mono]
  | z => simp
  | add _ _ i j => simp only [map_add,i,j]
  | scale _ _ i => simp only [map_smul,i]

theorem py_W (S : System a b) (n : ℕ) : py 0 (W S n) = py 0 (X 1 * S.r n) := by
  have z := py_eta 0 (S.B.r n)
  rw [eta,add_mul,map_add,CharTwo.add_eq_zero] at z
  rw [W,System.r,mul_add,map_add,map_add,z]

theorem mark_W (T : ℕ → ℕ → ℕ → K a b) (S : System a b) (n : ℕ) :
    mark T (W S n) = mark (fun x s k => T x s (k+1)) (py 0 (S.r n)) := by
  rw [← mark_py T,py_W,mark_py,mark_py]
  generalize S.r n = f
  induction f using by_mono with
  | h x y s t =>
    rw [show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono],mono_mul,mark_mono,mark_mono]
    simp [add_assoc,add_comm,add_left_comm]
  | z => simp
  | add _ _ i j => rw [mul_add,map_add,i,j,map_add]
  | scale _ _ i => rw [mul_smul_comm,map_smul,i,map_smul]

theorem py_mem (H : Lift G S ∨ Central G S) (h : eta ∣ S.J) (ha : 2 ≤ a) (l : ℕ) :
    py 0 (S.r l) ∈ span a b (fun x y s t =>
      x+l ≤ a ∧ x < a ∧ s < a ∧ y+t+l < 2*b ∧ t=0) := by
  have m : py 0 (S.r l) ∈ span a b (fun x y _ t =>
      x+l ≤ a ∧ x < a ∧ y+t+l < 2*b ∧ t=0) := by
    apply span_map _ (r_mem H _)
    intro x y s t p
    rw [py,onMono_apply]
    apply mono_mem; unfold shape at p; omega
  have k : py 0 (S.r l) ∈ span a b (fun _ _ s _ => s ≤ a-1) :=
    span_iff.mpr (degreeOf_le_iff.mp (deg_py H h l))
  exact span_mono (by intros; omega) (span_both m k)

def shadow (G : B1 a b 1) (S : System a b) (l c d e f : ℕ) (x s n : ℕ) : K a b :=
  if s+c+x+e+3 = 2*a+l then phi G S (cap a b (l+(a-1-(x+e))) (n+d+f+(a-1-(x+e))))
  else 0

theorem reflect_mark (l c d e f : ℕ) (T : ℕ → ℕ → ℕ → K a b)
    (h : ∀ x y s t, P x y s t → phi G S ⟨l,s+c,t+d,x+e,y+f⟩ = T x s (y+t))
    {p : Poly a b} (hp : p ∈ span a b P) :
    F G S l (mono c d e f * rev p) = mark T p := by
  unfold F rev
  induction hp using Submodule.span_induction with
  | mem p m =>
    obtain ⟨x,y,s,t,k,rfl⟩ := m
    rw [← rev,rev_mono,mono_mul,mark_mono,add_comm c,add_comm d,add_comm e,add_comm f]
    exact h x y s t k
  | zero => simp
  | add _ _ _ _ i j => simp only [map_add,mul_add,i,j]
  | smul _ _ _ i => simp only [map_smul,mul_smul_comm,i]

#print axioms reflect_mark
#print axioms py_mem
end
end Harborth.ThreeOdd47.Slot.Transfer
