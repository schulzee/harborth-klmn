import ThreeOdd47Tails
import ThreeOdd47Reduction
import ThreeOdd47Path
import ThreeOdd47Scalar

/-! #257 (24), restricted to the single stages plus one free terminal.
Two consecutive vertical moves spend the two complementary graph costs.
The paired stages are not needed to obtain #270 Input 1. -/
namespace Harborth.ThreeOdd47
open Finset Module Harborth.EvenStage.Positive.Filtration
open Harborth.TwoEven47 (graphs dualGraphs)
open Harborth.Even47 (A F)
noncomputable section
variable {a h d : ℕ} {Z : Type} [Field Z] [Algebra F Z] [Infinite Z]
variable (B : B1 a h (2*d+1)) (v : O d) (t : A (k a h) → Z) (u : O d → Z)
variable (φ : K a h →+* Z) (p q : ℕ → ℕ → ℤ)

/-- The row spaces have widths d−s at row s. The mixed-count inequality
starts with one extra width on side B. -/
structure Steps : Prop where
  initial : excess B + outer B + (a:ℤ)^2 - (p 0 d + q 0 (d+1)) ≤ gap B
  top : ∀ j ≤ min a h+1, p j 0 + q j 0 = 0
  terminal : ∀ i ≤ d, p (min a h+1) i + q (min a h+1) i = 0
  evalA : ∀ j ≤ min a h, ∀ i < d, p j (i+1) ≤ finrank Z (upA B v φ j) + p j i
  evalB : ∀ j ≤ min a h, ∀ i ≤ d, q j (i+1) ≤ finrank Z (upB B v φ j) + q j i
  diag : ∀ j ≤ min a h, ∀ i ≤ d, 0 < i → p j i + q j i ≤ p (j+1) i + q (j+1) i +
    (D u (graphs ((cut B).cells.block t v)) i + D u (dualGraphs ((cut B).cells.block t v)) i)

def fees (_s j : ℕ) : ℤ := if j ≤ min a h then r B v j else 0
def heights (s j : ℕ) : ℤ := (j:ℤ) * marginal d (degrees B v t u) s
def dims (d : ℕ) (p q : ℕ → ℕ → ℤ) (s j : ℕ) := p j (d-s) + q j (d-s)

theorem moves (hu : Function.Injective u) (g : Steps B v t u φ p q) :
    Path.Moves (min a h + 1) d (fees B v) (heights B v t u) (dims d p q) where
  top := fun j hj => by simp only [dims,tsub_self,g.top j hj]
  base := fun s _ => by simp [heights]
  eval := by
    intro s hs j hj
    unfold dims fees
    by_cases l : j ≤ min a h
    · rw [if_pos l,r,Nat.cast_add]
      have m := g.evalA j l (d-(s+1)) (by omega)
      have n := g.evalB j l (d-(s+1)) (by omega)
      rw [dim_upA,show d-(s+1)+1=d-s by omega] at m
      rw [dim_upB,show d-(s+1)+1=d-s by omega] at n
      omega
    rw [if_neg l,show j=min a h+1 by omega,g.terminal _ (by omega),g.terminal _ (by omega),zero_add]
  step := by
    intro s hs j hj
    have w := g.diag j (by omega) (d-s) (by omega) (by omega)
    rw [both_tails u _ hu s hs.le] at w
    have dif (r : ℕ) : heights B v t u r (j+1) - heights B v t u r j =
        marginal d (degrees B v t u) r := by unfold heights; push_cast; ring
    simp_rw [dif]
    exact w
  ordered := by
    intro s _ j _
    have h := marginal_decr (d:=d) (degrees B v t u)
      (weight_nonneg u ((cut B).cells.U t v)) s
    unfold Path.fare fees heights
    push_cast
    linarith only [h]

theorem stage (hd : 0 < d) (hu : Function.Injective u) (g : Steps B v t u φ p q) :
    Stage B v t u := by
  obtain ⟨C,lb,cmp⟩ := Path.optimize (moves B v t u φ p q hu g) hd
  refine ⟨C,?_,?_,?_⟩
  · have f := g.evalB 0 (Nat.zero_le _) d le_rfl
    rw [dim_upB] at f
    simp only [dims,tsub_zero] at lb
    unfold b0
    linarith only [lb,f,g.initial]
  · intro s hs j hj
    simpa only [Path.fare,fees,if_pos hj,heights] using cmp s hs j (by omega)
  · intro s hs
    have e : ¬ min a h + 1 ≤ min a h := by omega
    simpa only [Path.fare,fees,if_neg e,zero_add,heights,Nat.cast_add,Nat.cast_one] using
      cmp s hs (min a h + 1) le_rfl

def CutInputs : Prop := ∀ {a h d : ℕ}, 2 ≤ a → 2 ≤ h → 2 ≤ d →
    ∀ G : B1 a h (2*d+1), ∃ (v : O d) (p q : ℕ → ℕ → ℤ),
      Steps G v labels outerNodes (scalar a h (2*d+1)) p q

theorem list_estimate (inputs : CutInputs) : ListEstimate := by
  intro a h d ha hh hd G
  obtain ⟨v,p,q,g⟩ := inputs ha hh hd G
  let n := 2*d+1
  let : Nonempty (Vars a h n) := ⟨.inr v⟩
  let : Infinite (L a h n) :=
    Infinite.of_injective _ (IsFractionRing.injective (MvPolynomial (Vars a h n) F) (L a h n))
  exact ⟨L a h n,inferInstance,inferInstance,inferInstance,inferInstance,v,labels,outerNodes,
    independent_labels a h n,outer_injective a h n,
    stage G v labels outerNodes (scalar a h n) p q (by omega) (outer_injective a h n) g⟩

#print axioms list_estimate
#print axioms moves
#print axioms stage
end
end Harborth.ThreeOdd47
