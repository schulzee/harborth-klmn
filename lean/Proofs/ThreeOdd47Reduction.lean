import ThreeOdd47Hub
import ThreeOdd47Count
import ThreeOdd47Transfer
import TripCut

/-! #270, Theorem 2, conditional reduction. The hypotheses below identify
the outstanding list, lift and division arguments. No drawing hypothesis
is required beyond the continuous drawing model. -/
namespace Harborth.ThreeOdd47
open Harborth.TripArc Harborth.MainConjecture
open Harborth.Even47 (F A)
noncomputable section

def SingleGrid : Prop :=
  ∀ {a h}, 2 ≤ a → 2 ≤ h → ∀ B : B1 a h 1,
    ∃ (W U : Type) (_ : AddCommGroup W) (_ : Module (K a h) W)
      (_ : FiniteDimensional (K a h) W) (_ : AddCommGroup U) (_ : Module (K a h) U)
      (D : W →ₗ[K a h] Poly a h) (P : W →ₗ[K a h] U) (L : U →ₗ[K a h] W →ₗ[K a h] K a h)
      (m : ℕ → ℕ) (N : ℕ) (S : Poly a h → Prop),
        LiftCount B D 0 P L m N ∧ Division B D S

def ListEstimate : Prop :=
  ∀ {a h d}, 2 ≤ a → 2 ≤ h → 2 ≤ d → ∀ B : B1 a h (2*d+1),
    ∃ (Z : Type) (_ : Field Z) (_ : CharP Z 2) (_ : Algebra F Z) (_ : Infinite Z)
      (v : O d) (t : A (k a h) → Z) (u : O d → Z),
        AlgebraicIndependent F t ∧ Function.Injective u ∧ Stage B v t u

theorem price_bound (grid : SingleGrid) : SPo := by
  apply single
  intro a h ha hh B
  obtain ⟨W,U,_,_,_,_,_,D,P,L,m,N,S,hc,hd⟩ := grid ha hh B
  exact cost B D 0 P L hc S hd

theorem lower (grid : SingleGrid) (lists : ListEstimate) (a h d : ℕ)
    (ha : 2 ≤ a) (hh : 2 ≤ h) (hd : 2 ≤ d)
    (G : Drawing (2*a+1) (2*h+1) (2*d+1)) :
    H (2*a+1) (2*h+1) (2*d+1) ≤ TripArc.count G := by
  obtain ⟨B,hb⟩ := realizeTotal (by omega) (by omega) (by omega) G
  obtain ⟨Z,_,_,_,_,v,t,u,ht,hu,hs⟩ := lists ha hh hd B
  exact (table_bound B v t u ha hh ht hu hs (price_bound grid)).trans hb

theorem three_odd (grid : SingleGrid) (lists : ListEstimate) (a h d : ℕ)
    (ha : 2 ≤ a) (hh : 2 ≤ h) (hd : 2 ≤ d) :
    cr (2*a+1) (2*h+1) (2*d+1) = H (2*a+1) (2*h+1) (2*d+1) ∧
    Upper.rectilinear (2*a+1) (2*h+1) (2*d+1) = H (2*a+1) (2*h+1) (2*d+1) := by
  obtain ⟨G,eq⟩ := minimum_witness (2*a+1) (2*h+1) (2*d+1)
  have low := lower grid lists a h d ha hh hd G
  rw [eq] at low
  exact ⟨le_antisymm (cr_le_H ..) low,
    le_antisymm (Upper.rectilinear_le ..) (low.trans (cr_le_rectilinear ..))⟩

#print axioms price_bound
#print axioms lower
#print axioms three_odd
end
end Harborth.ThreeOdd47
