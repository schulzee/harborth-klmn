import TenSquareSum
import TenWeight
import TenFirstGauge
import TenDiscEnd
import TenDescent

/-! §11. Both uses of the column square. After the first division
the multiplier is v, and the input column degree decreases by one. -/
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K]
set_option maxHeartbeats 1600000

theorem caseI_zero (D : Data (Harborth.EvenStage.Joint 9 10) 9 10) (r : Row) (t : Col)
    (hx : D.x = rows _ _) (hu : D.u = cols _ _) (ho : orthogonal D.matrix)
    (adj : Adjacency D.matrix) (J : Arr (Harborth.EvenStage.Joint 9 10)) (fit : Fits (D.along (root r t)) J)
    (fin : Final J) (ii : CaseI D r t J) : J = 0 := by
  let _ := charP_genField_zmod2 (9+10)
  let _ : Infinite (Harborth.EvenStage.Joint 9 10) := Infinite.of_injective _
    (IsFractionRing.injective (MvPolynomial (Fin (9+10)) (ZMod 2)) (Harborth.EvenStage.Joint 9 10))
  have ind : D.JointIndependent := by
    intro v w
    obtain ⟨δ,h⟩ := generic_velocity (n:=9+10) (Fin.addCases v w)
    exact ⟨δ,fun i => by simp [hx,rows,h],fun i => by simp [hu,cols,h]⟩
  let E := D.along (root r t)
  obtain ⟨T,ht,disc,dg⟩ := ii.discrepancy fin fit hx hu
  have tr := fit.col_trace ind ho adj (path_root r t) rfl (D.root_binary r t)
  have lo := low_W D r t adj fit tr
  obtain ⟨Q,hq,w⟩ := Square.square D J r t adj tr (weightPoly D.u T) (weightPoly_degree _ T ht)
    4 le_rfl dg (fun _ => disc) fit.basic ind
    (fun f g e h nz => ⟨(fit.cap _ _ _ _ nz).2.1,(fit.cap _ _ _ _ nz).2.2.2,(fin _ _ _ _ nz).1⟩) lo
  have z := weighted_columns E J r ind fit fin T ht (rowStrip J 5) (Square.R D adj) Q hq w lo
  obtain ⟨ix,L,xf,ui⟩ := independent D hx hu
  obtain ⟨B,div,basic,cap,low,tr',small⟩ := first_quotient D r t fit fin ind ho adj z
    (horiz_extra D r t L xf ui ix ii)
  have lo' := col_low E adj tr' (by
    intro p q k l hp hq hk hl
    refine Eq.trans ?_ (small p q k l hp (by omega) hk (by omega))
    simp only [colE,PoleCoefficients.raw,LinearMap.comp_apply,LinearMap.mul_apply']
    congr 1
    funext u s v y
    simp only [mono,Pi.mul_apply,CharTwo.sub_eq_add]; ring)
  have g6 (s v y) : colStrip B 6 s v y = 0 := by
    unfold colStrip
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ =>
      sum_eq_zero fun k _ => sum_eq_zero fun l _ => ?_
    split
    · rw [show B i j k l = 0 by by_contra ne; have := cap i j k l ne; omega]
      simp
    · rfl
  obtain ⟨Q',hq',w'⟩ := Square.square D B r t adj tr' (weightPoly D.u ∅)
    (weightPoly_degree _ _ (by simp)) 3 (by decide)
    (by intros; simp [HH,g6]) (by intro e; omega) basic ind
    (fun f g e h nz => by have b := cap f g e h nz; exact ⟨by omega,by omega,low f g e h nz⟩) lo'
  have det := weighted_zero D r ind ∅ (by simp) (rowStrip B 5) (Square.R D adj) Q'
    (fun i => (hq' i).1) (fun i => (hq' i).2.1) w'
  have z' := second_strip D B (fun i s y => ((hq' i).2.2 s y).trans
    (by simp [det i (by simp),Tri.value])) (by
      intro i j k l ne e
      have b := cap i j k l ne
      exact ⟨low _ _ _ _ ne (by omega),by omega⟩)
  apply fit.zero_of_H hx hu ho adj
  intro u v y
  rw [rowStrip_divide div,z',mul_zero]

#print axioms caseI_zero
end
end Harborth.EvenStage.Ten

