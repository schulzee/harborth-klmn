import Even47Discrepancy
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

open Harborth.EvenStage.General
variable {U : ℕ → Slot a d} {j : ℕ}

def tailV (D : B1 a d) (J : Slot a d) (j : ℕ) (z : Powers) :=
  ∑ b ∈ range (z.u+1-d-2*j), ((2*j-1+b).choose b : K a d) *
    VM D (z.u-2*j-b) z.s (z.v+b) (z.y+1) J

theorem error_term (g : Ready D ha i J) (tw : Tower J U) (pr : Prior D J U j)
    (hj : 0 < j) {z : Powers} (nz : decode a d z J ≠ 0) :
    linearTest a d (errorAt D U j) (columnPart z j) = tailV D J j z := by
  have hz := g.shape.caps z.u z.v
  have ne : slice J z.u z.v z.s z.y ≠ 0 := nz
  have bds := hz.bounds ne
  have box : totalBox a d 0 z := by unfold totalBox;omega
  rw [part_eval _ box]
  let f := fun b => series (K a d) j b * errorAt D U j (shifted z j b)
  have cut : ∑ b ∈ range (z.u+1-j), f b = ∑ b ∈ range (z.u-d-j), f b := by
    symm
    apply sum_subset (range_mono (by omega))
    intro b hb hn
    rw [mem_range] at hb
    rw [mem_range] at hn
    unfold f
    rw [error_low g tw pr hj (shift_box box (by omega)) (by simp only [shifted];omega),mul_zero]
  rw [cut]
  unfold tailV
  by_cases h : z.u < d
  · simp [show z.u-d-j=0 by omega,show z.u+1-d-2*j=0 by omega]
  obtain ⟨c,_,_,eq,w⟩ := hz.high ne hj (by omega)
  have x := w.aCap
  have y := w.bCap
  have k := w.gCap
  have t := window_sum g tw pr w
  rw [show z.u+1-d-2*j=c-2*j by omega,show z.u=d+c-1 by omega]
  refine Eq.trans ?_ t
  rw [show d+c-1-d-j=c-1-j by omega]
  have last : ∀ b, b ∈ range (c-j) → b ∉ range (c-1-j) → f b = 0 := by
    intro b hb hn
    rw [mem_range] at hb hn
    unfold f
    rw [error_low g tw pr hj (shift_box box (by omega)) (by simp only [shifted];omega),mul_zero]
  rw [sum_subset (range_mono (by omega)) last]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_range] at hb
  have ht : z.v+b < z.u-j-b := by omega
  unfold f errorAt
  simp only [shifted,ht,if_true]
  simp [series,show j ≠ 0 by omega,balanced,shifted,balance,show z.s < a by omega,
    show z.y+1 < a by omega,show z.u=d+c-1 by omega,add_assoc]

#print axioms error_term
end
end Harborth.Even47.Ordered
