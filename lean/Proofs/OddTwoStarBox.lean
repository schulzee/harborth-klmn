import OddTwoStarDefs
import EvenScalarStrips
namespace Harborth.EvenStage.OddTwo.Star
open Harborth.EvenScalar
noncomputable section
variable {K : Type} [Field K] {a d : ℕ} {D : Data K (2*a+1) (2*d)} {J : Arr K a d}
variable (fit : Fits D J)
include fit

lemma mid_box : Box (a-1) (d-2) (a-3) (mid J) := by
  unfold mid col
  apply Box.sum; intro j
  apply Box.sum; intro k
  apply Box.sum; intro l
  by_cases nz : J ⟨d,by omega⟩ j k l = 0
  · simp only [nz,zero_mul]; exact ⟨fun _ _ => Deg.konst _,fun _ _ => Deg.konst _,fun _ _ => Deg.konst _⟩
  have h := fit.cap _ _ _ _ nz
  simp only [Cap,Side] at h
  simpa only [mul_assoc] using ((Box.konst (J ⟨d,by omega⟩ j k l)).mul (Box.powers k.val j.val l.val)
    (g:=a-1) (h:=d-2) (i:=a-3) (by omega) (by omega) (by omega))

lemma row_small (hd : d = 3) : row J = 0 := by
  have z (i j l) : J i j (Fin.last (a+1)) l = 0 := by
    by_contra ne
    have h := fit.cap _ _ _ _ ne
    simp only [Cap,Side,Fin.val_last] at h
    omega
  funext u v y
  simp [row,z]

lemma F_cap (j l) (nz : J ⟨d,by omega⟩ j ⟨a-1,by omega⟩ l ≠ 0) (ha : 3 ≤ a) :
    j.val+3 ≤ d ∧ l.val+4 ≤ a := by
  have h := fit.cap _ _ _ _ nz
  simp only [Cap,Side] at h
  omega

lemma top_box : Box (a-3) (d-3) (a-4) (top J) := by
  unfold top col
  apply Box.sum; intro j
  apply Box.sum; intro k
  apply Box.sum; intro l
  by_cases nz : J (Fin.last (d+1)) j k l = 0
  · simp only [nz,zero_mul]; exact ⟨fun _ _ => Deg.konst _,fun _ _ => Deg.konst _,fun _ _ => Deg.konst _⟩
  have h := fit.cap _ _ _ _ nz
  simp only [Cap,Side,Fin.val_last] at h
  simpa only [mul_assoc] using ((Box.konst (J (Fin.last (d+1)) j k l)).mul (Box.powers k.val j.val l.val)
    (g:=a-3) (h:=d-3) (i:=a-4) (by omega) (by omega) (by omega))

lemma row_box : Box (d-1) (d-4) (a-3) (row J) := by
  unfold row
  apply Box.sum; intro i
  apply Box.sum; intro j
  apply Box.sum; intro l
  by_cases nz : J i j (Fin.last (a+1)) l = 0
  · simp only [nz,zero_mul]; exact ⟨fun _ _ => Deg.konst _,fun _ _ => Deg.konst _,fun _ _ => Deg.konst _⟩
  have h := fit.cap _ _ _ _ nz
  simp only [Cap,Side,Fin.val_last] at h
  simpa only [mul_assoc] using ((Box.konst (J i j (Fin.last (a+1)) l)).mul (Box.powers i.val j.val l.val)
    (g:=d-1) (h:=d-4) (i:=a-3) (by omega) (by omega) (by omega))

end
end Harborth.EvenStage.OddTwo.Star
