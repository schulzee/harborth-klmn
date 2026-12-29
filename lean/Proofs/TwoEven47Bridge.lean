import TwoEven47Samples
import TwoEven47Reduction
import Even47ParityDrawing
import TripTwo

namespace Harborth.TwoEven47
open Harborth.EvenStage.Positive.Filtration Even47 Harborth.MainConjecture Harborth.TripArc
noncomputable section
variable {a d n : ℕ}

def labels (i : A (a+d)) : K a d := lam (index a d i)

/-- Remaining dimension loss under the diagonal cut. The auxiliary nodes
need only be distinct. They can be chosen independently of the grid nodes. -/
def CutInputs : Prop := ∀ {a d n : ℕ}, 2 ≤ a → 2 ≤ d → ∀ B : Table a d n, ∀ b : Fin n,
  ∃ y : Fin n → K a d, Function.Injective y ∧
    let M := (merged (index a d) B).cells.block labels b
    ∀ l i, 1 ≤ i → i < n → dimA B y l i + dimB B y l i ≤
      D y (graphs M) i + D y (dualGraphs M) i + (dimA B y (l+1) i + dimB B y (l+1) i)

theorem table_gap (h : CutInputs) (ha : 2 ≤ a) (hd : 2 ≤ d)
    (B : Table a d n) (b : Fin n) :
    2*excess (grid b B) - twiceSigma (grid b B) ≤
      2*((ThreeOdd47.fullCount B:ℤ) - H (2*a) (2*d) n) := by
  let : Nonempty (T a d ⊕ T a d) := ⟨.inl (.inl ⟨0,by omega⟩)⟩
  let : Infinite (K a d) :=
    Infinite.of_injective _ (IsFractionRing.injective (MvPolynomial (T a d ⊕ T a d) F) (K a d))
  obtain ⟨y,hy,g⟩ := h ha hd B b
  have hx : AlgebraicIndependent F (labels (a:=a) (d:=d)) :=
    (independent_nodes a d).comp (fun i => .inr (index a d i))
      (Sum.inr_injective.comp (index a d).injective)
  have steps : Steps (grid b B) y ((merged (index a d) B).cells.block labels b)
      (dimA B y) (dimB B y) :=
    ⟨fun l => by rw [dimA,dimB,D_zero,D_zero,add_zero],
      evalA B b hy,evalB B b hy,g⟩
  rw [full_count B b]
  exact reduction _ _ b (by omega) hx hy steps (mixed_count B y hy b (Nat.div_le_self n 2))

theorem drawing_gap (h : CutInputs) (ha : 2 ≤ a) (hd : 2 ≤ d) (hn : 0 < n)
    (D : Drawing (2*a) (2*d) n) :
    ∃ G : B1 a d, 2*excess G - twiceSigma G ≤ 2*((count D:ℤ) - H (2*a) (2*d) n) := by
  obtain ⟨B,hB⟩ := ThreeOdd47.realizeTotal (by omega) (by omega) hn D
  refine ⟨grid ⟨0,hn⟩ B,(table_gap h ha hd B ⟨0,hn⟩).trans ?_⟩
  omega

theorem bridge (h : CutInputs) : Parity.GridBridge :=
  fun _ _ _ ha hd hn D _ => drawing_gap h ha hd (by omega) D

theorem exact_cr (h : CutInputs) (g : ExactGrid) (ha : 0 < a) (hd : 0 < d) (hn : 0 < n) :
    cr (2*a) (2*d) n = H (2*a) (2*d) n := by
  by_cases ea : a = 1
  · subst a
    exact (k2mn _ _ (by omega) hn).1
  by_cases ed : d = 1
  · subst d
    have e : Parity.Reorder 2 (2*a) n (2*a) 2 n := by simp [Parity.Reorder]
    rw [Parity.cr_reorder e,Parity.reorder_H e]
    exact (k2mn _ _ (by omega) hn).1
  obtain ⟨w,⟨_,_,_,D,_,rfl⟩,eq⟩ := Parity.realized_min (by omega : 0 < 2*a) (by omega : 0 < 2*d) hn
  rw [Parity.six_total] at eq
  obtain ⟨G,t⟩ := drawing_gap h (by omega) (by omega) hn D
  have s := g (by omega) (by omega) G
  apply le_antisymm (cr_le_H ..)
  omega

#print axioms table_gap
#print axioms drawing_gap
#print axioms bridge
#print axioms exact_cr
end
end Harborth.TwoEven47

