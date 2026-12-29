import TenFirstBoost
import TenFirstDivide
import TenFirstAlt
import TenColumnHalf
import TenShape
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.PoleCoefficients Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {D : Data K 9 10} {J B : Arr K}
    {P : Pairing K 9 10}
set_option maxHeartbeats 1800000

variable [CharP K 2] [Infinite K]
theorem first_quotient (D : Data K 9 10) (r : Row) (t : Col)
    (F : Fits (D.along (root r t)) J) (fin : Final J) (ind : D.JointIndependent)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (zero : ∀ i s y, eval J (D.u i) s (D.u i) y = 0) (extra : HorizExtra D r t J) :
    ∃ B : Arr K, (∀ u s v y, eval J u s v y = (u-v)*eval B u s v y) ∧
      Basic (D.along (root r t)) B ∧ Cap1 B ∧ low1 B ∧
      Data.ColumnTrace (m:=4) (n:=5) (D.along (root r t)) adj (eval B) ∧
      ∀ p q k l : ℕ, p ≤ 5 → p+q ≤ 9 → k ≤ 1 → l ≤ 4 →
        raw (D.along (root r t)) p q k l (eval B) = 0 := by
  let A := D.along (root r t)
  obtain ⟨B,div,sy,cap,low⟩ := first_divide F (fun i j k l ne => (fin i j k l ne).1) zero
  have row := F.col_trace ind ho adj (path_root r t) rfl (D.root_binary r t)
  have alt := first_alt F ind ho adj (path_root r t) rfl div sy cap
    (first_diag F (path_root r t) rfl row zero)
  have basic : Basic A B := by
    refine ⟨?_,alt,?_⟩
    · intro i j k l ne
      have := cap i j k l ne
      unfold Cap
      omega
    intro p i q j pq ij bit
    have z := F.cross p i q j pq ij bit
    rw [div] at z
    exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr (D.hu.ne ij))
  have high := first_boost r t ind div cap low extra (fun _ _ _ a b e =>
    raw_two F (path_root r t) rfl row zero (by omega) (by omega) e)
  have key := first_half F (path_root r t) rfl row zero div cap high
  exact ⟨B,div,basic,cap,low,basic.col_trace ind ho adj (path_root r t) rfl
    (D.root_binary r t) key,transport_next F (path_root r t) rfl cap div⟩

#print axioms first_quotient
end
end Harborth.EvenStage.Ten
