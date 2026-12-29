import ThreeOdd47FirstFaceB
namespace Harborth.ThreeOdd47.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b r j m n u v' : ℕ} {G : B1 a b 1} {S : System a b}
variable {f g : Poly a b}

set_option maxHeartbeats 900000 in
theorem diff_B_edge (H : Lift G S ∨ Central G S) (r : ℕ)
    {x y s t : ℕ} (p : faceA a b j x y s t) (hx : x=a) :
    diff G S.B r (X 1 * mono x y s t) = M G (X 1 * coeffs S.B r * rev (mono x y s t)) := by
  unfold faceA at p
  let U : Poly a b := mono s y s t
  let V : Poly a b := mono s t s y
  let D : Poly a b := X 1 * mono x y s t
  have hm : U + V ∈ span a b (rectB (a-1) (b-1) (a-1) (b-1)) :=
    Submodule.add_mem _ (mono_mem (by unfold rectB; omega)) (mono_mem (by unfold rectB; omega))
  have hξ : (xi * X 1 : Poly a b) ∈ span a b (rectB 1 1 1 0) := by
    rw [mul_comm,show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono]]
    apply shift_mem xi_mem
    unfold rectB; intros; omega
  have de : eta ∣ U + V := by
    have l : py 0 U = py 0 V := by simp [py,U,V,onMono_apply,add_comm]
    simpa only [map_add,l,CharTwo.add_self_eq_zero,add_zero] using py_dvd (U+V)
  have dz : wz ∣ xi * X 1 * (U+V) := by
    rw [mul_assoc]
    exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right de _)
  have m : xi * X 1 * (U+V) ∈ span a b (rectB a b a b) :=
    span_mul hξ hm (by unfold rectB; intros; omega)
  obtain ⟨Z,mZ,e⟩ := remove m dz
  have h₁ : sym D = xi * X 1 * U := by
    rw [sym,show D = mono x (y+1) s t by unfold D; simp [mono,pow_succ]; ring,rho_mono]
    unfold U xi mono
    rw [show x=s+1 by omega,pow_succ,pow_succ,pow_succ]
    ring
  have h₂ : mono x y s t = X 0 * U := by
    change (mono x y s t : Poly a b) = _
    unfold U mono
    rw [show x=s+1 by omega,pow_succ]
    ring
  have h₃ : rev (mono x y s t) = X 2 * V := by
    rw [rev_mono]
    unfold V mono
    rw [show x=s+1 by omega,pow_succ]
    ring
  have h₄ : rev D = X 3 * (X 2 * V) := by
    unfold D rev
    rw [map_mul,rename_X,← rev,h₃]; rfl
  have rd : residue D D = wz * (v*Z) := by
    rw [residue,h₁,h₄,show wz * (v*Z) = v*(wz*Z) by ac_rfl,← e]
    unfold D theta v
    rw [h₂]
    ring_nf
    simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]
  have z : M G (coeffs S.B r * (X 0 * X 1 * V)) = 0 := by
    have mh : X 0 * X 1 * V ∈ span a b (fun _ _ s t => s<a ∧ t<b) := by
      rw [show (X 0 * X 1 : Poly a b) = mono 1 1 0 0 by simp [mono]]
      unfold V
      rw [mono_mul]; apply mono_mem; omega
    exact free_target G (span_mul (coeffB_mem H r) mh (by unfold faceB; intros; omega))
  rw [diff,eval_step (stopB H),rd,test_v H r mZ,← e,h₁,h₃,← map_add]
  rw [← zero_add (M G (X 1 * _ * _)),← z,← map_add]
  congr 1
  unfold xi
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

#print axioms diff_B_edge
end
end Harborth.ThreeOdd47.Slot.First
