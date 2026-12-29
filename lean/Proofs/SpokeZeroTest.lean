import SpokeZeroLow
import SpokeZeroBox
import ParallelSmallOddOrders

/-! The leading spoke polynomial at arbitrary a. At a = 0 the low
rectangle is the whole index set. -/
namespace Harborth.BasePaper.Spoke
open Harborth.ParallelSmallOdd
noncomputable section
variable {a d h : ℕ} {K : Type} [Field K] [CharP K 2]
    (G : Grid K (2*a+1) (2*d)) (D : TripArc.Stars (2*a+1) (2*d) (2*h+1))
    (hd : 0 < d) {z : Fin (2*h+1) → K} (hz : Function.Injective z)
    (F : Index a d h → Index a d h → K)

include hd hz

theorem low_zero
    (zero : ∀ i j u v, Pencil.Meets D (Pencil.starC i u) (Pencil.starC j v) →
      low F (G.w u) (G.w v) (z i) (z j) = 0) :
    ∀ p q, p.k ≤ h → q.k ≤ h → F p q = 0 := by
  let b := a+d-1
  let r (p : Index a d h) : Fin (b+1+1) := ⟨p.j,by have := p.hj; unfold b; omega⟩
  have eq : collect r Index.k h F = 0 := by
    apply G.order_zero D hd rfl (b:=b) (by unfold b; omega) hz
    intro i j u v meet
    rw [readTerm_collect]
    exact zero i j u v (matrix_meets D i j u v meet)
  refine collect_inj r Index.k (h:=h) ?_ F (by rw [eq]; intros; rfl)
  exact fun p q x y => Index.ext (congrArg Fin.val x) y

theorem e0_zero
    (zero : ∀ i j u v, Pencil.Meets D (Pencil.starC i u) (Pencil.starC j v) →
      ∑ p, ∑ q, F p q * e0 p (G.w u) (z i) * e0 q (G.w v) (z j) = 0) :
    ∀ p q, p.k ≤ h → q.k ≤ h → F p q = 0 := by
  apply low_zero G D hd hz F
  intro i j u v meet
  rw [low_eq]
  exact zero i j u v meet

#print axioms e0_zero
end
end Harborth.BasePaper.Spoke
