import ThreeOdd47TransferSupport

/-! R96 §10. The two canonical representatives modulo the two linear factors. -/
namespace Harborth.ThreeOdd47.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

def px (n : ℕ) : Poly a b →ₗ[K a b] Poly a b :=
  onMono fun x y s t => mono (x+s-n) y (min (x+s) n) t
def py (n : ℕ) : Poly a b →ₗ[K a b] Poly a b :=
  onMono fun x y s t => mono x (y+t-n) s (min (y+t) n)

theorem by_mono (C : Poly a b → Prop) (h : ∀ x y s t, C (mono x y s t))
    (z : C 0) (add : ∀ f g, C f → C g → C (f+g))
    (scale : ∀ (c : K a b) f, C f → C (c • f)) (f) : C f := by
  have hf := span_all f
  induction hf using Submodule.span_induction with
  | mem f m => obtain ⟨x,y,s,t,_,rfl⟩ := m; exact h x y s t
  | zero => exact z
  | add _ _ _ _ i j => exact add _ _ i j
  | smul c _ _ i => exact scale _ _ i

theorem px_base (n : ℕ) (f : Poly a b) : px n (px 0 f) = px n f := by
  induction f using by_mono with
  | h => simp [px,onMono_apply]
  | z => simp
  | add _ _ i j => simp only [map_add,i,j]
  | scale _ _ i => simp only [map_smul,i]

theorem py_base (n : ℕ) (f : Poly a b) : py n (py 0 f) = py n f := by
  induction f using by_mono with
  | h => simp [py,onMono_apply]
  | z => simp
  | add _ _ i j => simp only [map_add,i,j]
  | scale _ _ i => simp only [map_smul,i]

theorem px_xi (n : ℕ) (f : Poly a b) : px n (xi*f) = 0 := by
  induction f using by_mono with
  | h x y s t =>
    rw [show (xi : Poly a b) = mono 1 0 0 0 + mono 0 0 1 0 by simp [xi,mono],add_mul]
    simp [px,mono_mul,onMono_apply,add_left_comm,add_comm,CharTwo.add_self_eq_zero]
  | z => simp
  | add _ _ i j => rw [mul_add,map_add,i,j,zero_add]
  | scale _ _ i => rw [mul_smul_comm,map_smul,i,smul_zero]

theorem py_eta (n : ℕ) (f : Poly a b) : py n (eta*f) = 0 := by
  induction f using by_mono with
  | h x y s t =>
    rw [show (eta : Poly a b) = mono 0 1 0 0 + mono 0 0 0 1 by simp [eta,mono],add_mul]
    simp [py,mono_mul,onMono_apply,add_left_comm,add_comm,CharTwo.add_self_eq_zero]
  | z => simp
  | add _ _ i j => rw [mul_add,map_add,i,j,zero_add]
  | scale _ _ i => rw [mul_smul_comm,map_smul,i,smul_zero]

theorem px_v (f : Poly a b) : px 0 (v*f) = X 0 * X 3 * px 0 f := by
  induction f using by_mono with
  | h x y s t =>
    rw [show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
    simp only [mono_mul,px,onMono_apply]
    simp [mono,pow_add]; ring
  | z => simp
  | add _ _ i j => rw [mul_add,map_add,i,j,map_add,mul_add]
  | scale _ _ i => rw [mul_smul_comm,map_smul,i,map_smul,mul_smul_comm]

theorem py_v (f : Poly a b) : py 0 (v*f) = X 2 * X 1 * py 0 f := by
  induction f using by_mono with
  | h x y s t =>
    rw [show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
    simp only [mono_mul,py,onMono_apply]
    simp [mono,pow_add]; ring
  | z => simp
  | add _ _ i j => rw [mul_add,map_add,i,j,map_add,mul_add]
  | scale _ _ i => rw [mul_smul_comm,map_smul,i,map_smul,mul_smul_comm]

theorem factor (u v : Poly a b) (x s n : ℕ) :
    u+v ∣ u^x*v^s + u^(x+s-n)*v^min (x+s) n := by
  have h (p q : ℕ) : u+v ∣ u^p*v^q + u^(p+q) := by
    rw [pow_add,← mul_add,← CharTwo.sub_eq_add]
    apply dvd_mul_of_dvd_right
    rw [add_comm,← CharTwo.sub_eq_add]
    exact sub_dvd_pow_sub_pow _ _ _
  have k := dvd_add (h x s) (h (x+s-n) (min (x+s) n))
  rw [show x+s-n + min (x+s) n = x+s by omega,add_add_add_comm,
    CharTwo.add_self_eq_zero,add_zero] at k
  exact k

def low (f : Poly a b) := px (a-1) f + py (b-1) f + px (a-1) (py (b-1) f)

theorem divisible (f : Poly a b) : wz ∣ f + low f := by
  induction f using by_mono with
  | h x y s t =>
    have h := mul_dvd_mul (factor (X 0 : Poly a b) (X 2) x s (a-1))
      (factor (X 1) (X 3) y t (b-1))
    simp only [low,px,py,onMono_apply]; unfold mono wz
    convert h using 1
    ring
  | z => simp [low]
  | add f g i j =>
    rw [show low (f+g) = low f + low g by unfold low; simp only [map_add]; ac_rfl,
      add_add_add_comm]
    exact dvd_add i j
  | scale c f i =>
    rw [show low (c • f) = c • low f by simp [low,smul_add],← smul_add,smul_eq_C_mul]
    exact dvd_mul_of_dvd_right i _

#print axioms divisible
end
end Harborth.ThreeOdd47.Slot.Transfer
