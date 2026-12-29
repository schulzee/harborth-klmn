import TenSecond
import TenLow
import TenRecoverStrip
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] (D : Data K 9 10) (r : Row) (t : Col) {J B : Arr K}
open Harborth.ParallelSmallOdd

theorem second_z [CharP K 2] (adj : Adjacency D.matrix)
    (tr : D.RowTrace (a:=4) (d:=5) adj (eval B)) (lo : Low D B)
    (F : Row → K → K → K)
    (hF : ∀ a x y, eval B x (D.x a) y (D.x a) = (x+y)*F a x y) :
    (∀ a p q, p ≤ 3 → q ≤ 3 → response (D.tournaments adj a) D.u (F a) p q = 0) ∧
    (∀ a p, p ≤ 4 → response (D.tournaments adj a) D.u (F a) p p = 0) :=
  ⟨row_low D adj tr lo F hF, low_Z_diag D adj tr F hF⟩

theorem second_zero [Infinite K] {Q : Fin 3 → Fin 4 → K} (div : Divided J B)
    (strip : ∀ s v y, colStrip B 5 s v y = qVal Q s v)
    (z : ∀ a u v, eval B u (D.x a) v (D.x a) = 0) :
    Q = 0 ∧ colStrip J 5 = 0 := by
  have root (a : Row) (v : K) : qVal Q (D.x a) v = 0 := by
    rw [← strip _ _ (D.x a)]
    exact series_inj D.hu (by decide : 7 ≤ 10)
      (c:=fun e : Fin 7 => colStrip B e.val (D.x a) v (D.x a))
      (fun i => by rw [← stripSeries,z]) 5
  have coef (i : Fin 3) (v : K) : series (Q i) v = 0 := by
    apply series_inj D.hx (by decide : 3 ≤ 9) (c:=fun i => series (Q i) v) _ i
    intro a
    rw [← root a v]
    simp only [qVal,series,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have eq : Q = 0 := by
    funext i j
    exact series_inj D.hu (by decide : 4 ≤ 10) (c:=Q i) (fun b => coef i (D.u b)) j
  refine ⟨eq,?_⟩
  funext s v y
  rw [div.col,strip,eq]
  simp [qVal]

#print axioms second_z
#print axioms second_zero
end
end Harborth.EvenStage.Ten
