import TwoOdd47LiftBuild
import TwoOdd47LiftDim
import TwoOdd47GridDivide

namespace Harborth.TwoOdd47
open Harborth.ThreeOdd47 Harborth.ThreeOdd47.Slot
open Harborth.ThreeOdd47.Slot.Lim (diagA diagB topA topB inside S Tm labA labB
  evalA evalB moment reduced Normalized Vect Coeff raw emb tau Ext Index value)
open Finset Matrix Module LinearMap
open Harborth.Even47 (F weight)
open Harborth.EvenStage.OrderOne.Shift Harborth.SplitAll Harborth.Even47.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

open Harborth.ThreeOdd47.Slot.Lim.Tagged
variable (G : B1 a b 1)
theorem pickA (A : BuildA G) (j : ℕ) :
    ∃ T : Fin (sigmaA G 0 j) → Tail a b, ∀ _ : 1 ≤ j,
      (∀ i, Nonempty (PosA G j (T i))) ∧
      LinearIndependent (K a b) (fun i => (T i).e j) := by
  by_cases hj : 1 ≤ j
  · obtain ⟨u,li,hu⟩ := pick (limA G j) (dimA G j hj)
    have get (i : Fin (sigmaA G 0 j)) : ∃ T : Tail a b, Nonempty (PosA G j T) ∧
        xi * T.e j + topA (u i) ∈ span a b (inside a b) := by
      have hja : j ≤ a := by
        by_contra! h
        have z : u i = 0 := by
          funext k
          have := k.1.isLt
          omega
        exact li.ne_zero i z
      exact A j hj hja _ (hu i)
    choose T p e using get
    refine ⟨T,fun _ => ⟨p,?_⟩⟩
    apply recover _ (inj (a:=a) (b:=b) (S a) (Tm a b) (by unfold S Tm;intros;omega)) _ li xi
    · intro i
      simpa only [topA,mono_eq] using e i
    · intro i
      simp [inside,expo,S,Tm]
      omega
  exact ⟨fun _ => nilTail a b,fun h => (hj h).elim⟩


theorem pickB (A : BuildB G) (j : ℕ) :
    ∃ T : Fin (sigmaB G 0 j) → Tail a b, ∀ _ : 1 ≤ j,
      (∀ i, Nonempty (PosB G j (T i))) ∧
      LinearIndependent (K a b) (fun i => (T i).e j) := by
  by_cases hj : 1 ≤ j
  · obtain ⟨u,li,hu⟩ := pick (limB G j) (dimB G j hj)
    have get (i : Fin (sigmaB G 0 j)) : ∃ T : Tail a b, Nonempty (PosB G j T) ∧
        eta * T.e j + topB (u i) ∈ span a b (inside a b) := by
      have hja : j ≤ b := by
        by_contra! h
        have z : u i = 0 := by
          funext k
          have := k.2.1.isLt
          omega
        exact li.ne_zero i z
      exact A j hj hja _ (hu i)
    choose T p e using get
    refine ⟨T,fun _ => ⟨p,?_⟩⟩
    apply recover _ (inj (a:=a) (b:=b) (Tm b a) (S b) (by unfold S Tm;intros;omega)) _ li eta
    · intro i
      simpa only [topB,mono_eq] using e i
    · intro i
      simp [inside,expo,S,Tm]
      omega
  exact ⟨fun _ => nilTail a b,fun h => (hj h).elim⟩


theorem families (ha : 2 ≤ a) (hb : 2 ≤ b) (G : B1 a b 1) : Nonempty (Families G) := by
  choose U hu using pickA G (buildA G ha (divideA ha hb))
  choose V hv using pickB G (buildB G hb (divideB ha hb))
  exact ⟨⟨U,V,fun j h _ i => Classical.choice ((hu j h).1 i),fun j h _ i =>
    Classical.choice ((hv j h).1 i),fun j h _ => (hu j h).2,fun j h _ => (hv j h).2⟩⟩

#print axioms families
end
end Harborth.TwoOdd47
