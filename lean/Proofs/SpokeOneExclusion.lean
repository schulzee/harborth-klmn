import SpokeGrid
import SpokeZeroTest
import SpokeOneMixed
import SpokeZeroCoeff

namespace Harborth.BasePaper.Spoke.One
open Harborth.ParallelSmallOdd Harborth.Upper
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {d h : ℕ}
  (G : Grid K 3 (2*d)) (D : TripArc.Stars 3 (2*d) (2*h+1))
  (hd : 0 < d) {z : Fin (2*h+1) → K} (hz : Function.Injective z)
  (F H : Mat K d h)

lemma meets {e f : Edge 3 (2*d) (2*h+1)}
    (h : D.matrix K e f ≠ 0) : Pencil.Meets D e f := by
  by_cases s : Separate e f
  · right
    rw [D.matrix_free s] at h
    intro z
    exact h (by rw [z,Nat.cast_zero])
  · exact .inl s

lemma reverse {e f : Edge 3 (2*d) (2*h+1)}
    (h : Pencil.Meets D e f) : Pencil.Meets D f e := by
  rcases h with h|h
  · exact .inl fun k => h ⟨k.1.symm,k.2.2.1.symm,k.2.1.symm,k.2.2.2.symm⟩
  · right; rwa [D.wt_symm]

include hd hz
variable [Infinite K]

/-- Step 1: only a strictly low and a strictly high radial index can pair. -/
theorem sparse (L : Leading G z D F H) : Sparse F := by
  have lo := e0_zero (a:=1) G D hd hz F L.zero
  have hi := grid_zero G hd F L.sym lo (fun i j k =>
    L.grid (i,j) (i,k) (.inl fun he => he.1 rfl))
  intro p q ne
  have nlo : ¬ (p.k ≤ h ∧ q.k ≤ h) := fun e => ne (lo p q e.1 e.2)
  have nhi : ¬ (h ≤ p.k ∧ h ≤ q.k) := fun e => ne (hi p q e.1 e.2)
  have := p.k_le
  have := q.k_le
  omega

/-- Steps 2 and 3: the extreme powers of the spoke series are the traces
    of the mixed block. Its evaluations vanish on the same mixed pairs. -/
theorem exclusion (L : Leading G z D F H) : False := by
  have sp := sparse G D hd hz F H L
  have zero : side F = 0 := by
    refine (G.order_one D hd rfl (b:=d) (by omega) hz (mid H) (side F) (rev F) ?_ ?_ ?_).2.1
    · intro i j u v meet
      rw [first_eval G F H sp L.sym]
      exact L.first i j u v (matrix_meets D i j u v meet)
    · intro i u v hm
      exact mixed F sp _ _ _ _ (G.diff v.1 v.2) (L.mixed i u v (meets D hm))
    · intro j v u hm
      rw [rev_eval]
      exact mixed F sp _ _ _ _ (G.diff v.1 v.2) (L.mixed j u v (reverse D (meets D hm)))
  apply L.ne
  funext p q
  by_contra hn
  rcases sp p q hn with ⟨a,b⟩|⟨a,b⟩
  · exact hn (side_zero F zero p q a (by omega))
  · exact hn ((L.sym p q).trans (side_zero F zero q p b (by omega)))

#print axioms exclusion
end
end Harborth.BasePaper.Spoke.One
