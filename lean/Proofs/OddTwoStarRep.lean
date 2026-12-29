import OddTwoStarDetect
namespace Harborth.EvenStage.OddTwo.Star
open Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] {a d : ℕ} {D : Data K (2*a+1) (2*d)} {J : Arr K a d}

lemma rep_col (fit : Fits D J) (i : Fin (d+2)) (hi : d ≤ i.val) (v : K) :
    Rep (a+1) (a-3) (fun s y => col J i s v y) := by
  unfold col
  apply Rep.sum;intro j
  apply Rep.sum;intro k
  apply Rep.sum;intro l
  by_cases z : J i j k l = 0
  · simp only [z,zero_mul];exact Rep.zero
  have e := (fit.cap i j k l z).2.1
  unfold Side at e
  simp only at e
  simpa only [mul_right_comm (J i j k l) (v^j.val)] using
    (Rep.mono (L:=a+1) (b:=a-3) (J i j k l * v^j.val) k.val l.val (by omega) (by omega))

lemma rep_row (fit : Fits D J) (y : K) :
    Rep (d+1) (d-4) (fun u v => row J u v y) := by
  unfold row
  apply Rep.sum;intro i
  apply Rep.sum;intro j
  apply Rep.sum;intro l
  by_cases z : J i j (Fin.last (a+1)) l = 0
  · simp only [z,zero_mul];exact Rep.zero
  have e := (fit.cap i j _ l z).2.2
  simp only [Side,Fin.val_last] at e
  convert Rep.mono (L:=d+1) (b:=d-4) (J i j (Fin.last (a+1)) l * y^l.val)
    i.val j.val (by omega) (by omega) using 1
  funext u v;ring

#print axioms rep_col
#print axioms rep_row
end
end Harborth.EvenStage.OddTwo.Star
