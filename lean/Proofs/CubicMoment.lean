import CubicMomentEquations
import CubicSecond

/-! K567 §6. The low tests have all eleven moments. The other four
have ten, leaving a single vector ρ independent of the row. -/
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Finset
noncomputable section
variable {K : Type} [Field K]

variable [CharP K 2]
variable (D : EvenStage.Data K 11 8) (r : Fin 11) (t : Fin 8) (η : Fin 11 → Fin 8 → Bool)
variable (C : Coeff K 5 4 3) (adj : Adjacency D.matrix)
    (ind : SixColumn.Independent D.u)
    (col : Collapse D t η) (keys : (D.along (root r t)).Keys 1 C)
    (row : (D.along (root r t)).RowTrace (a:=5) (d:=4) adj (eval C))
include ind col keys row
theorem ten [Infinite K] {c : K} (top_eq : ∀ s v y, top C s v y = c*s^3) :
    ∃ (k : Fin 11 → Tri K 8) (ρ : Fin 4 → K),
      (∀ a, Tri.Sym (k a)) ∧ (∀ a i j, k a i j ≠ 0 → i.val+j.val ≤ 4) ∧
      (∀ a, k a 4 0 = c*D.x a^3) ∧
      (∀ a x y, eval C x (D.x a) y (D.x a) = (x-y)^2 * Tri.value (k a) x y) ∧
      (∀ a, ∀ p ≤ 3, ∀ q ≤ 3, test D.u (switched (D.tournaments adj a) (η a)) (k a) p q = 0) ∧
      (∀ a (q : Fin 4), test D.u (switched (D.tournaments adj a) (η a)) (k a) 4 q.val =
        (lagrangeWeight D.x a)⁻¹ * ρ q) := by
  choose Q sym cap fac using fun a => first C (D.x a)
  let T := fun a => switched (D.tournaments adj a) (η a)
  obtain ⟨lo,ρ,hi⟩ := Harborth.Family.Moments.rhoc D.hx
    (fun a => response (T a) D.u (Tri.value (Q a)))
    (trace_powers D r t η C adj col keys row Q sym fac)
  choose k sk bk eq using fun a => second (T:=T a) D.hu ind (sym a) (cap a) (lo a)
  have val (a x y) : eval C x (D.x a) y (D.x a) = (x-y)^2 * Tri.value (k a) x y := by
    rw [fac,eq,sq,mul_assoc]
  have feq (a) : (fun x y => (x-y) * Tri.value (k a) x y) = Tri.value (Q a) :=
    funext fun x => funext fun y => (eq a x y).symm
  refine ⟨k,ρ,sk,bk,fun a => second_top (bk a) (val a) (fun v => top_eq _ v _),val,?_,?_⟩
  · intro a p hp q hq
    unfold test
    rw [feq a]
    exact lo a p q hp hq
  intro a q
  unfold test
  rw [feq a]
  exact hi a q

#print axioms ten
end
end Harborth.BasePaper.Spoke.Cubic
