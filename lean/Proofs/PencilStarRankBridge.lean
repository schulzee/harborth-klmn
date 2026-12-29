import PencilStarRankFrame
import PencilStarRankFold
namespace Harborth.BasePaper.Pencil.Star
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
variable {K I : Type} [Field K] [Fintype I] {p q : ℕ}

open Harborth.Upper
variable {l m n c C : ℕ} {v : V l m n} [CharP K 2]
    {L : Nodes K l m n} (D : TripArc.Stars l m n)

namespace Frame
variable (A : Frame L v I)

omit [CharP K 2] in
lemma reduce (u : Edge l m n → Edge l m n → K) :
    (∑ i, ∑ j, if D.order v (other v (A.edge i)) < D.order v (other v (A.edge j)) then
      u (A.edge i) (A.edge j) else 0) =
    (∑ e, ∑ d, if ordered D v e d then u e d else 0) := by
  apply Fintype.sum_of_injective A.edge A.edge_inj
  · intro e he
    have nh : ¬incident v e := fun h => he (A.onto e h)
    simp [ordered,nh]
  · intro i
    apply Fintype.sum_of_injective A.edge A.edge_inj
    · intro e he
      have nh : ¬incident v e := fun h => he (A.onto e h)
      simp [ordered,nh]
    · intro j
      simp [ordered,A.inc]

def outer (f g : Fin p → K) : Tensor K p := Matrix.of fun i j => f i * g j

omit [CharP K 2] in
lemma outer_value (f g : Fin p → K) (x y : K) :
    value (outer f g) x y = evalV f x * evalV g y := by
  unfold evalV value pairing
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [outer,Matrix.of_apply,powers]
  ring

lemma kernel (hn : c+C+1 = n) (size : p+q = degree v) (z : Tensor K q)
    (hz : ∀ f, starBilin L D c C p q v z f = 0) : (A.data D hn size).Kernel z := by
  intro f g
  specialize hz (symmMap K p (outer f g))
  unfold starBilin at hz
  rw [← A.reduce D] at hz
  refine Eq.trans ?_ hz
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [Data.test,Data.entry,data,number_lt]
  split
  · have e (x y : K) : value (hollow K p (symmMap K p (outer f g))) x y =
        evalV f x * evalV g y + evalV f y * evalV g x := by
      rw [← outer_value,← outer_value]
      exact pair_J _ _ _
    rw [e]
    ring
  · rfl

end Frame
end
end Harborth.BasePaper.Pencil.Star
