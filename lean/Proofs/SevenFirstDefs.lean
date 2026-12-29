import EvenStageDivide
import EvenStageStart
import PoleCoefficientsAll
import ResidueDoubleBasics

/-! Seven-row order two, §5. The horizontal moment only needs the
first row and the second column as arguments at the leading strip. -/
namespace Harborth.BasePaper.Spoke.Seven
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Harborth.ResidueDouble
open Harborth.PoleCoefficients Finset
noncomputable section
variable {K : Type} [Field K] {d n : ℕ}

abbrev Horiz (K : Type) (d : ℕ) := Fin 7 → Fin 7 → Fin (2*d) → K

variable (D : Data K 7 (2*d)) (T : Fin 7 → Tournament (Fin (2*d))) (A : Horiz K d)

def HH : (K → K → K) →ₗ[K] K where
  toFun F := ∑ a, ∑ j, ∑ b, lagrangeWeight D.x a * lagrangeWeight D.u j *
    lagrangeWeight D.x b * A a b j * F (D.x a) (D.u j)
  map_add' _ _ := by simp [mul_add,sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def First (J : Func K) (P : K → K → K) :=
  ∃ Q : Fin 7 → Tri K (2*d),
    (∀ a, Tri.Sym (Q a) ∧ Tri.Bound (Q a) ∧ Tri.Width (d-1) (Q a) ∧
      ∀ u v, J u (D.x a) v (D.x a) = (u+v)^2 * Tri.value (Q a) u v) ∧
    (∑ a, lagWt D.x a ^ 2 * (D.x a)⁻¹ *
      (∑ i, ∑ j, tourEntry (K:=K) ((T a).adj i j) * lagWt D.u i * lagWt D.u j *
        D.u i * ((D.u i + D.u j) * Tri.value (Q a) (D.u i) (D.u j)) ^ 2)) =
      HH D A (fun s v => s * P s v ^ 2)

end
end Harborth.BasePaper.Spoke.Seven

