import TenFirstQuotient
import TenAffine
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.PoleCoefficients Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {D : Data K 9 10} {J B : Arr K}
    {P : Pairing K 9 10}
set_option maxHeartbeats 1800000

open Harborth.EvenScalar
lemma coeff_box (Q : Fin 2 → Fin 3 → K) :
    EvenScalar.Box 1 2 0 (fun s v _ => value Q s v) := by
  have b (i : Fin 2) (j : Fin 3) :
      EvenScalar.Box 1 2 0 (fun s v _ => Q i j * s^i.val * v^j.val) := by
    have e := (EvenScalar.Box.konst (Q i j)).mul (EvenScalar.Box.powers i.val j.val 0)
      (g:=1) (h:=2) (i:=0) (by omega) (by omega) (by decide)
    simpa only [pow_zero,mul_one,mul_assoc] using e
  simp only [value,Fin.sum_univ_two,Fin.sum_univ_three]
  exact (((b 0 0).add (b 0 1)).add (b 0 2)).add (((b 1 0).add (b 1 1)).add (b 1 2))

variable [CharP K 2] [Infinite K] [Algebra (ZMod 2) K]

lemma horiz_extra (D : Data K 9 10) (r : Row) (t : Col)
    (L : Subfield K) (hx : ∀ i, D.x i ∈ L) (hu : AlgebraicIndependent L D.u)
    (xind : AlgebraicIndependent (ZMod 2) D.x) (caseI : CaseI D r t J) : HorizExtra D r t J := by
  obtain ⟨δ,Q,d,_,aux,choice⟩ := caseI
  intro q l hq hl
  rcases choice with ng | ⟨_,eq⟩
  · have z (s v y) : colStrip J 6 s v y = 0 := by
      unfold colStrip
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ =>
        sum_eq_zero fun h _ => ?_
      split_ifs with e
      · simp [ng i j k h e]
      rfl
    simp [HH,z]
  have gauge := Nine.affine_output D r t δ (by omega) Q L hx hu xind aux
  obtain ⟨M,supp,replace⟩ := Discrepancy.replace D r t gauge
  let G := fun s v y => (s+y) * value Q s v * s^2 * v^q * y^l
  have box : EvenScalar.Box 7 8 7 G := by
    have b := EvenScalar.Box.w.mul (coeff_box Q) (g:=2) (h:=2) (i:=1)
      (by decide) (by decide) (by decide)
    have e := b.mul (EvenScalar.Box.powers 2 q l) (g:=7) (h:=8) (i:=7)
      (by decide) (by omega) (by omega)
    simpa only [G,mul_assoc] using e
  simp only [eq]
  rw [replace G box]
  unfold Discrepancy.total Discrepancy.block
  refine sum_eq_zero fun j _ => sum_eq_zero fun p _ => sum_eq_zero fun a _ => ?_
  by_cases pa : p=a
  · subst a; simp [G,CharTwo.add_self_eq_zero]
  by_cases ne : M p j a = 0
  · simp [ne]
  have z : value Q (D.x p) (D.u j) = 0 := by
    have e := supp p j a pa ne
    rw [Nine.co_value,Fin.sum_univ_two]
    simpa only [Discrepancy.root,Discrepancy.atCol,Eight.atY,Fin.val_zero,Fin.val_one,
      pow_zero,pow_one,mul_one,one_mul,mul_comm] using e
  simp [G,z]
#print axioms horiz_extra
end
end Harborth.EvenStage.Ten
