import Even47KeysVM
import Even47KeysDescent
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i m c p q e g h : ℕ} {D : B1 a d} {J Q : Slot a d}
set_option maxHeartbeats 1300000

theorem multiply_box (hJ : J ∈ spanOf (totalBox a d (i+1))) :
    wSlot a d * J ∈ spanOf (totalBox a d i) := by
  induction hJ using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨z,hz,rfl⟩ := hz
    have eq : wSlot a d * mono z =
        mono ⟨z.u,z.s+1,z.v,z.y⟩ + mono ⟨z.u,z.s,z.v,z.y+1⟩ := by
      funext b r k t
      simp only [Pi.mul_apply,Pi.add_apply,wSlot,mono,pow_succ]; ring
    rw [eq]
    apply Submodule.add_mem <;> apply mon_mem <;> simp only [totalBox] at * <;> omega
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hX hY => rw [mul_add];exact Submodule.add_mem _ hX hY
  | smul x X _ hX => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hX

theorem vm_rec (D : B1 a d) (J : Slot a d) (p e g h : ℕ) :
    VM D p e g h (wSlot a d * J) = VM D p (e+1) g h J + VM D p e g (h+1) J := by
  simp only [VM,LinearMap.coe_mk,AddHom.coe_mk,Limits.vertical,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
      simp only [Pi.mul_apply,wSlot,pow_succ]; ring

theorem vm_stage {ha : 0 < a} (hJ : J ∈ spanOf (totalBox a d i))
    (orig : wSlot a d ^ i * J ∈ W D ha) (hp : p < d) (he : e < a)
    (hg : g+e < a+d) (hh : h+e < 2*a) : VM D p e g h J = 0 := by
  induction e generalizing i h J with
  | zero =>
    apply vm_short
    refine Submodule.span_le.mpr ?_ hJ
    rintro _ ⟨z,hz,rfl⟩
    apply mon_mem; unfold totalBox at hz;omega
  | succ e ih =>
    cases i with
    | zero =>
      rw [pow_zero,one_mul] at orig
      exact vm_W orig hp he hg hh
    | succ i =>
      have hZ := ih (i:=i+1) (h:=h+1) hJ orig (by omega) (by omega) (by omega)
      rw [pow_succ,mul_assoc] at orig
      have hP := ih (i:=i) (h:=h) (multiply_box hJ) orig (by omega) (by omega) (by omega)
      rw [vm_rec,hZ,add_zero] at hP
      exact hP

theorem psi_split (D : B1 a d) (J : Slot a d) (p e g h : ℕ) :
    H D (zSlot a d * J * mono ⟨p,e,g,h⟩) =
    hmon D J (p+1) e g h + hmon D J p e (g+1) h + VM D p e g h J := by
  change viaSum D _ = _
  rw [via_free]
  unfold hmon
  rw [← hh_split]
  apply congrArg₂ (· + ·)
  · unfold HH;apply congrArg; funext r b t
    apply sum_congr rfl;intro k _
    simp only [Pi.mul_apply,Pi.add_apply,zSlot,mono,pow_succ];ring
  · simp only [VM,LinearMap.coe_mk,AddHom.coe_mk]
    apply congrArg; funext k b t
    apply sum_congr rfl; intro r _
    simp only [Pi.mul_apply,zSlot,mono];ring

def nextSide (a d : ℕ) (z : Powers) := z.u+2 ≤ d ∧ z.s < a

theorem next_test {ha : 0 < a} (sh : Shape (i+1) Q) (orig : wSlot a d ^ i * J ∈ W D ha)
    (eq : J = wSlot a d * Q) (tests : HorizontalTests D J) {z : Powers}
    (safeZ : safe a d z) (side : nextSide a d z) :
    H D (wz a d * Q * mono z) = 0 := by
  have eq2 : wz a d * Q = zSlot a d * J := by
    rw [eq]; funext b r k t; simp only [Pi.mul_apply,wz,wSlot,zSlot];ring
  have box : J ∈ spanOf (totalBox a d i) := eq.symm ▸ multiply_box sh.box
  unfold safe at safeZ
  unfold nextSide at side
  cases z with
  | mk p e g h =>
    simp only at safeZ side
    rw [eq2,psi_split,tests (p+1) e g h (by omega) (by omega) (by omega) (by omega),
      tests p e (g+1) h (by omega) (by omega) (by omega) (by omega),
      vm_stage (p:=p) (e:=e) (g:=g) (h:=h) box orig (by omega) (by omega) (by omega) (by omega),zero_add,zero_add]

#print axioms vm_stage
#print axioms next_test
end
end Harborth.Even47.Ordered
