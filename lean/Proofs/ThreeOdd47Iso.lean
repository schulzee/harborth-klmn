import ThreeOdd47Dir
import ThreeOdd47Raw
namespace Harborth.ThreeOdd47.Slot
open MvPolynomial
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S T : System a b}

theorem direct_prod {f g : Poly a b} (hf : f ∈ directed a b) (hg : g ∈ directed a b) :
    f * rev g ∈ span a b (fun i j k l =>
      i+k+1 < 4*a ∧ j+l+1 < 4*b ∧ i+l+2 < 2*a+2*b ∧ j+k+2 < 2*a+2*b) := by
  unfold directed four at *
  have h := span_rev (Q:=fun i j k l =>
    i+k < 2*a ∧ j+l < 2*b ∧ j+k < a+b ∧ i+l < a+b-1) hg (by intros; omega)
  apply span_mul hf h
  intros; omega

theorem mixed_iso (hs : Lift G S) (ht : Lift G T)
    (h : M G (wz * S.A.r 0 * T.B.r 0) = 0) :
    M G (wz*S.direct*rev T.direct) = 0 := by
  have hA := likeA hs ht (l:=0) (g:=0) (h:=0) le_rfl le_rfl
  have hB := likeB ht hs (l:=0) (g:=0) (h:=0) le_rfl le_rfl
  simp only [mono,pow_zero,one_mul,mul_one] at hA hB
  have hC : M G (wz * (rev (S.B.r 0) * rev (T.A.r 0))) = 0 := by
    apply pre_free
    have h₁ := span_rev (Q:=fun _ _ s t => s < a ∧ t < b) (boundB hs 0)
      (by unfold tailB; intros; omega)
    have h₂ := span_rev (Q:=fun _ _ s t => s < a ∧ t < b) (boundA ht 0)
      (by unfold tailA; intros; omega)
    apply span_mul h₁ h₂
    intros; omega
  rw [System.direct,System.direct,show rev (T.A.r 0 + rev (T.B.r 0)) =
    rev (T.A.r 0) + rev (rev (T.B.r 0)) from map_add (rename flip) _ _,rev_rev,
    show wz*(S.A.r 0+rev (S.B.r 0))*(rev (T.A.r 0)+T.B.r 0) =
      wz*S.A.r 0*rev (T.A.r 0) + wz*T.B.r 0*rev (S.B.r 0) +
      wz*S.A.r 0*T.B.r 0 + wz*(rev (S.B.r 0)*rev (T.A.r 0)) by ring,
    map_add,map_add,map_add,hA,hB,h,hC]
  simp

theorem pair_iso (hs : Lift G S) (ht : Lift G T)
    (h : M G (wz * S.A.r 0 * T.B.r 0) = 0) (g : M G (wz * T.A.r 0 * S.B.r 0) = 0) :
    pairing G (ordered G S.direct) (ordered G T.direct) = 0 := by
  have hp : wz*S.direct*rev T.direct ∈ four a b (4*a) (4*b) (2*a+2*b) (2*a+2*b) := by
    rw [mul_assoc]
    apply span_mul wz_mem (direct_prod (bound_direct hs) (bound_direct ht))
    intros; omega
  have e : rev (wz*S.direct*rev T.direct) = wz*T.direct*rev S.direct := by
    rw [rev,map_mul,map_mul,← rev,← rev,← rev,rev_wz,rev_rev]
    ring
  rw [← R_pair,mask_rule G hp ⟨eta*S.direct*rev T.direct,by unfold wz xi eta;ring⟩,
    e,mixed_iso hs ht h,mixed_iso ht hs g,add_zero]

#print axioms pair_iso
end
end Harborth.ThreeOdd47.Slot
