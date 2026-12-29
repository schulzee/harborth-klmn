import ThreeOdd47FirstBox
namespace Harborth.ThreeOdd47.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b r j m n u v' : ℕ} {G : B1 a b 1} {S : System a b}
variable {f g : Poly a b}

def sym (f : Poly a b) := f + rho f
def residue (f g : Poly a b) := theta * sym g + X 1 * xi * (f + rev f)

theorem sym_dvd (f : Poly a b) : xi ∣ sym f := by
  induction f using by_mono with
  | h x y s t =>
    have l := dvd_add (factor (X 0 : Poly a b) (X 2) x s 0) (factor (X 0) (X 2) s x 0)
    rw [add_comm s x,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero] at l
    rw [sym,rho_mono]
    convert dvd_mul_of_dvd_right l (X 1^y * X 3^t) using 1
    · rfl
    unfold mono; ring
  | z => simp [sym]
  | add _ _ i k => rw [sym,map_add,add_add_add_comm]; exact dvd_add i k
  | scale _ _ i =>
    rw [sym,map_smul,← smul_add,smul_eq_C_mul]
    exact dvd_mul_of_dvd_right i _

theorem py_rho_base (u : Poly a b) : py 0 (rho u) = rho (py 0 u) := by
  induction u using by_mono with
  | h => rw [rho_mono]; simp only [py,onMono_apply,rho_mono]
  | z => simp
  | add _ _ i k => simp only [map_add,i,k]
  | scale _ _ i => simp only [map_smul,i]

theorem sym_restrict (h : py 0 f = py 0 g) : wz ∣ sym f + sym g := by
  apply double_dvd (dvd_add (sym_dvd _) (sym_dvd _))
  simpa only [sym,map_add,py_rho_base,h,CharTwo.add_self_eq_zero,add_zero] using py_dvd (sym f + sym g)

theorem residue_dvd (h : py 0 f = py 0 g) : wz ∣ residue f g := by
  have v : eta ∣ rho f + rev f := by
    simpa only [map_add,py_rho_base,py_rev,CharTwo.add_self_eq_zero,add_zero] using py_dvd (rho f + rev f)
  have t : wz ∣ theta * sym f + X 1 * xi * (f + rev f) := by
    have k := mul_dvd_mul (sym_dvd f) (dvd_refl (eta : Poly a b))
    have l := mul_dvd_mul (dvd_refl (xi : Poly a b)) v
    convert dvd_add (dvd_mul_of_dvd_left k (X 2)) (dvd_mul_of_dvd_left l (X 1)) using 1
    · rfl
    unfold sym theta xi eta Slot.v
    ring_nf
    simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]
  have m := dvd_add (dvd_mul_of_dvd_right (sym_restrict h) theta) t
  rw [mul_add,add_add_add_comm,CharTwo.add_self_eq_zero,zero_add] at m
  exact m

theorem sym_mem (h : f ∈ span a b (rectB m n m v')) : sym f ∈ span a b (rectB m n m v') := by
  apply Submodule.add_mem _ h
  apply span_map rho.toLinearMap h
  intro x y s t k
  rw [AlgHom.toLinearMap_apply,rho_mono]
  apply mono_mem; unfold rectB at *; omega

theorem residue_mem
    (h : f ∈ span a b (rectB m n m n)) (k : g ∈ span a b (rectB m u m v'))
    (le : n ≤ u) (lt : n ≤ v'+1) :
    residue f g ∈ span a b (rectB (m+1) (u+1) (m+1) (v'+1)) := by
  have q : (theta : Poly a b) ∈ span a b (rectB 1 1 1 1) := by
    rw [show (theta : Poly a b) = mono 1 1 0 0 + mono 0 0 1 1 by simp [theta,mono,Slot.v]]
    exact Submodule.add_mem _ (mono_mem (by unfold rectB; decide)) (mono_mem (by unfold rectB; decide))
  have w : (X 1 * xi : Poly a b) ∈ span a b (rectB 1 1 1 0) := by
    rw [show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono]]
    apply shift_mem xi_mem
    unfold rectB; intros; omega
  have l : f + rev f ∈ span a b (rectB m n m n) :=
    Submodule.add_mem _ h (span_rev h (by unfold rectB; intros; omega))
  exact Submodule.add_mem _ (span_mul q (sym_mem k) (by unfold rectB; intros; omega))
    (span_mul w l (by unfold rectB; intros; omega))

theorem eval_step {T : Tail a b} (h : stop T) (r : ℕ) (f g : Poly a b) :
    M G (shift T r * sym g) + M G (xi * shift T (r+1) * (f + rev f)) =
    M G (coeffs T r * sym g) + M G (next T r * residue f g) := by
  rw [← map_add,← map_add,step h r,shift_next h r]
  congr 1
  unfold residue
  ring

#print axioms residue_dvd
#print axioms residue_mem
end
end Harborth.ThreeOdd47.Slot.First
