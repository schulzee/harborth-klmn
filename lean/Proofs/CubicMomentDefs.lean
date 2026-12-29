import SevenTraceDefs
import CubicIncidenceDefs
import CubicTop
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Finset
noncomputable section
variable {K : Type} [Field K]

def test (u : Fin 8 → K) (T : Tournament (Fin 8)) (k : Tri K 8) (p q : ℕ) :=
  response T u (fun x y => (x-y) * Tri.value k x y) p q

def switched (T : Tournament (Fin 8)) (η : Fin 8 → Bool) : Tournament (Fin 8) where
  adj i j := T.adj i j + (if η i then 1 else 0) + (if η j then 1 else 0)
  irrefl i := by rw [T.irrefl,zero_add,CharTwo.add_self_eq_zero]
  complete i j ne := by
    generalize (if η i then (1:ZMod 2) else 0) = a
    generalize (if η j then (1:ZMod 2) else 0) = b
    linear_combination T.complete i j ne + CharTwo.add_self_eq_zero a + CharTwo.add_self_eq_zero b

lemma switched_entry [CharP K 2] (T : Tournament (Fin 8)) (η : Fin 8 → Bool) (i j : Fin 8) :
    tourEntry (K:=K) ((switched T η).adj i j) = tourEntry (T.adj i j) +
      (if η i then 1 else 0) + (if η j then 1 else 0) := by
  cases hi : η i <;> cases hj : η j <;> simp [switched,hi,hj,tourEntry_add]

def correction (D : Data K 11 8) (η : Fin 11 → Fin 8 → Bool) : Func K →ₗ[K] K where
  toFun J := ∑ p, ∑ j, lagrangeWeight D.x p ^ 2 * lagrangeWeight D.u j *
    (if η p j then 1 else 0) * ∑ i, lagrangeWeight D.u i * J (D.u i) (D.x p) (D.u j) (D.x p)
  map_add' := by intros; simp [mul_add,sum_add_distrib]
  map_smul' := by
    intros
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end
end Harborth.BasePaper.Spoke.Cubic
