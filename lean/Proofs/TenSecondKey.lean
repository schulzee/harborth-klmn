import TenSecondLow
import TenColumnBase
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] (D : Data K 9 10) (r : Row) (t : Col) {J B : Arr K}
open Harborth.PoleCoefficients
lemma second_key [CharP K 2] (cap : NextCap B) (div : Divided J B)
    (fst : FirstTests D J) : Key D B := by
  have e (p q k l) :
      functional (a:=4) (d:=5) D (eval B) (mono p k q l) = E D J p q k l := by
    simp only [functional,E,LinearMap.comp_apply,LinearMap.mul_apply']
    congr 1
    funext u s v y
    simp only [div u s v y,Pi.mul_apply,mono,CharTwo.sub_eq_add]
    ring
  intro i j a b z
  have h := cap i j a b z
  rw [e,e]
  by_cases ord : i.val ≤ j.val
  · left; exact fst _ _ _ _ (by omega) (by omega) (by omega)
  · right; exact fst _ _ _ _ (by omega) (by omega) (by omega)

#print axioms low_first
#print axioms second_low
#print axioms second_key
end
end Harborth.EvenStage.Ten
