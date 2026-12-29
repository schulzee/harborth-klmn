import FourColumnDescentStar
import FourColumnDescentDiagonal

/-! Four-column Condition I, §6 Step 3. Each coefficient of J includes
the row factor s+Y. Three rounds of diagonal detection and exact division
therefore kill the entire leading tensor. -/
namespace Harborth.FourColumn
open Harborth.ParallelSmallOdd Harborth.BasePaper.Spoke.NoPole Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a n : ℕ} {u : Fin 4 → K} {s : Fin n → K}
  {J : Tensor K a 2} {R : Pairing K n 4} {k : Fin 4}

theorem descent (ha : 0 < a) (hn : n=2*a+1) (hs : Function.Injective s)
    (hu : Function.Injective u) (adj : Adjacency R) (ho : orthogonal R) (ord : Orders R)
    (low : Low J) (d : Diagonal s J) (sym : Sym s u J) (cross : Cross s u R J)
    (z : Step2 a s u R k (topH s J) (midJ s u J)) : J = 0 := by
  have aux (m : ℕ) (Q : Tensor K a 2)
      (l : Low Q) (b : Diagonal s Q) (sy : Sym s u Q) (c : Cross s u R Q)
      (keys : Step2 a s u R k (topH s Q) (midJ s u Q))
      (endpt : next^[m] Q = 0) : Q = 0 := by
    induction m generalizing Q with
    | zero => exact endpt
    | succ m ih =>
      have diag (i) : sample Q (u i) (u i) = 0 := by
        apply detector ha hn hs ord b
        intro e h he hh
        exact separate hu b c e h (fun p q hp hq =>
          pair_zero hn hs hu adj ho l sy keys p q e h hp hq he hh) i
      have ne := ih _ (next_low Q) (next_diag Q s b) (sym_next hu l diag sy)
        (cross_next hu l diag c) (step2_next keys) endpt
      apply sample_inj (d:=2) hu (by decide)
      intro i j
      rw [divide hu l diag,ne]
      simp [sample]
  exact aux 3 J low d sym cross z (by
    funext i j; fin_cases i <;> fin_cases j <;> rfl)

#print axioms descent
end
end Harborth.FourColumn
