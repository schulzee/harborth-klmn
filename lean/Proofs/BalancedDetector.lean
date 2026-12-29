import BalancedDescent

namespace Harborth.Paper2
open Harborth.Paper1 Harborth.Paper2.Balanced
variable {n a b : ℕ}

theorem balanced_forward (size : a+b+3=n) (lo : b ≤ a) (hi : a ≤ b+2)
    (L : Tournament (Fin n)) : DetectorHolds L a b := by
  let _ := charP_genField_zmod2 n
  have good : (biformMat L (genNodes n (ZMod 2)) a b).det ≠ 0 := by
    apply (rowTest_iff _ _).mpr
    intro f hf
    have hfbox : Box (a+1) (b+1) (evalBiv f) :=
      ⟨Function.uncurry f, fun x y => by simp only [evalBiv,Fintype.sum_prod_type]; rfl⟩
    have rad : Rad L a b (evalBiv f) := by
      rintro g ⟨c,hc⟩
      have e : g = evalBiv (Function.curry c) := by
        funext x y
        rw [hc,Fintype.sum_prod_type]; rfl
      rw [e]
      simpa only [rowTest,B,W,char2_sub_eq_add] using hf (Function.curry c)
    have z := trivial_radical size lo hi hfbox rad
    apply transitive_detector_nondegenerate size (genNodes_injective n (ZMod 2))
    intro g
    simp [transitiveForm,z]
  exact ⟨good,biform_rat_of_char2_det_ne_zero L good⟩

theorem balanced_detector (size : a+b+3=n) (lo : b ≤ a+2) (hi : a ≤ b+2)
    (L : Tournament (Fin n)) : DetectorHolds L a b := by
  by_cases h : b ≤ a
  · exact balanced_forward size h hi L
  have p := balanced_forward (show b+a+3=n by omega) (by omega) lo (reverseTournament L)
  exact ⟨(biformMat_det_ne_zero_iff_reverse L _ a b).mpr p.1,
         (biformMat_det_ne_zero_iff_reverse L _ a b).mpr p.2⟩

#print axioms balanced_detector
end Harborth.Paper2
