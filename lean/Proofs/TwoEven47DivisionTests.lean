import TwoEven47DivisionShift

/-! R95 Lemma 8.2(a). Ordinary splits, and the one extra split. -/
namespace Harborth.TwoEven47.Inject.Division
open Harborth.Even47 (B1 K A)
open MvPolynomial Finset
noncomputable section
variable {a b j : ℕ} {G : B1 a b} {T : Tail a b} {J f g : Poly a b}

theorem shift_test (H : Regular G T) (r : ℕ)
    (h : f ∈ span a b (fun x y s t => x<a ∧ s<a ∧ y<b ∧ t<b ∧ (y+1<b ∨ s+1<a))) :
    M G (wz * shift T r * f) = 0 := by
  by_cases z : r=0
  · subst r
    rw [shift_zero]
    exact H.van _ _ (span_mono (by unfold tbox; intros; omega) h)
  simp only [shift,if_neg z,mul_sum,sum_mul,map_sum,mul_smul_comm,smul_mul_assoc,map_nsmul]
  refine sum_eq_zero fun l hl => ?_
  have p := (mem_Ico.mp hl).1
  have k := H.van l _ (shift_mem (x:=l-r) (y:=l) (s:=0) (t:=0) h
    (by unfold tbox; intros; omega))
  rw [show wz * (mono (l-r) l 0 0 * T.r l) * f =
    wz * T.r l * (mono (l-r) l 0 0 * f) by ac_rfl,k,nsmul_zero]

theorem next_test (H : Regular G T) (r : ℕ) (h : f ∈ central a b) :
    M G (wz * next T r * f) = 0 := by
  simp only [next,mul_sum,sum_mul,map_sum,mul_smul_comm,smul_mul_assoc,map_nsmul]
  refine sum_eq_zero fun l hl => ?_
  have p := (mem_Ico.mp hl).1
  have k := H.van (l+1) _ (shift_mem (x:=l-r) (y:=l) (s:=0) (t:=0) h
    (by unfold tbox; intros; omega))
  rw [show wz * (mono (l-r) l 0 0 * T.r (l+1)) * f =
    wz * T.r (l+1) * (mono (l-r) l 0 0 * f) by ac_rfl,k,nsmul_zero]

def width (a b : ℕ) : Pred := fun x y s t => x<a ∧ s<a ∧ y<b ∧ t≤b

theorem free_wz (H : Regular G T) (r : ℕ)
    (h : f ∈ span a b (fun x y s t => x≤a ∧ s≤a ∧ y<b ∧ t≤b)) (d : wz ∣ f) :
    M G (shift T r * f) = 0 := by
  obtain ⟨w,rfl⟩ := d
  rw [mul_left_comm,← mul_assoc]
  apply shift_test H
  apply span_iff.mpr
  intro m hm
  have x := quotient_bound h m hm 0 a (fun _ p => p.1)
  have y := quotient_bound h m hm 1 (b-1) (by intros; omega)
  have s := quotient_bound h m hm 2 a (fun _ p => p.2.1)
  have t := quotient_bound h m hm 3 b (fun _ p => p.2.2.2)
  omega

theorem total_free (H : Regular G T) (r : ℕ) (h : f ∈ span a b (width a b)) (d : wz ∣ f) :
    M G (shift T r * f) = 0 :=
  free_wz H r (span_mono (by unfold width; intros; omega) h) d

theorem split_free (H : Regular G T) (r : ℕ) (h : f ∈ span a b (width a b)) (d : eta ∣ f) :
    M G (xi * shift T r * f) = 0 := by
  rw [mul_comm xi,mul_assoc]
  exact free_wz H r (span_mul xi_mem h (by unfold width; intros; omega))
    (mul_dvd_mul (dvd_refl _) d)

#print axioms split_free
#print axioms total_free
end
end Harborth.TwoEven47.Inject.Division
