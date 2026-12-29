import TwoEven47Level
import TwoEven47Dual
import TwoEven47Transfer

namespace Harborth.TwoEven47
open Even47 Module Harborth.EvenStage.Positive.Filtration Harborth.MainConjecture
noncomputable section
variable {a d n : ℕ} {L α : Type} [Field L] [Fintype α]

/-- Input to the complementary cut. The two dimensions are kept separate
because the width of the second space can exceed that of the first. -/
structure Steps (G : B1 a d) (y : Fin n → L) (M : Fin n → Matrix α α L)
    (p q : ℕ → ℕ → ℤ) : Prop where
  stop : ∀ l, p l 0 + q l 0 = 0
  evalA : ∀ l i, i < n → p l (i+1) ≤ finrank (K a d) (spaceA G l) + p l i
  evalB : ∀ l i, i < n → q l (i+1) ≤ finrank (K a d) (spaceB G l) + q l i
  diag : ∀ l i, 1 ≤ i → i < n → p l i + q l i ≤
    D y (graphs M) i + D y (dualGraphs M) i + (p (l+1) i + q (l+1) i)

variable {G : B1 a d} {y : Fin n → L} {M : Fin n → Matrix α α L}
  {p q : ℕ → ℕ → ℤ} [Infinite L]

theorem Steps.moves (h : Steps G y M p q) (hy : Function.Injective y) :
    Moves G n (w (D y (graphs M))) (fun l i => p l i + q l i) where
  stop := h.stop
  eval := by
    intro l i hi
    simp only [sigma,Nat.cast_add]
    linarith only [h.evalA l i (by omega),h.evalB l i (by omega)]
  diag := by
    intro l t ht
    rw [list_cost y M hy ht.le]
    exact h.diag l _ (by omega) (by omega)

omit [Infinite L] in
theorem Steps.start (h : Steps G y M p q) (hk : 2 ≤ a+d) :
    2*(p 0 (n/2) + q 0 (n-n/2)) ≤
      2*(p 0 (n/2) + q 0 (n/2)) + Parity.eps n * sigma G 0 := by
  unfold Parity.eps
  by_cases e : n%2 = 0
  · rw [show n-n/2 = n/2 by omega,e]
    simp
  rw [show n-n/2 = n/2+1 by omega,show n%2 = 1 by omega]
  simp only [sigma,level_zero G hk,Nat.cast_add,Nat.cast_one,one_mul]
  linarith only [h.evalB 0 (n/2) (by omega)]

variable [Algebra F L] [CharP L 2] (B : BipTable (a+d) (Fin n))
    (x : A (a+d) → L) (base : Fin n)

/-- Two-even transfer with the bipartite variance paid, for either parity of n.
The input mixed bound and Steps are the remaining geometric-table interface. -/
theorem reduction (hk : 2 ≤ a+d) (hx : AlgebraicIndependent F x)
    (hy : Function.Injective y) (h : Steps G y (B.cells.block x base) p q)
    {mix : ℤ} (mixed : tau a d n ≤ mix + (p 0 (n/2) + q 0 (n-n/2))) :
    2*excess G - twiceSigma G ≤
      2*((gridCount G:ℤ) + B.count + mix - H (2*a) (2*d) n) := by
  have v := (B.estimate x y hk hx hy base).2
  rw [Fintype.card_fin] at v
  change BipTable.eightVariance n (w (D y (graphs (B.cells.block x base)))) ≤ _ at v
  have r := transfer (h.moves hy) (tc:=B.count) (h.start hk) mixed
  linarith only [v,r]

#print axioms Steps.moves
#print axioms Steps.start
#print axioms reduction
end
end Harborth.TwoEven47
