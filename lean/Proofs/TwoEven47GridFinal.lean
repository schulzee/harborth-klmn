import TwoEven47GridMake
import TwoEven47ProductTests
import TwoEven47Exchange
import TwoEven47Final

namespace Harborth.TwoEven47.Positive
open Even47 Even47.Ordered Grid
open Harborth.MainConjecture Harborth.TripArc
noncomputable section
set_option maxHeartbeats 1500000

/-- The only remaining input from §§8–11. -/
def Uniqueness : Prop :=
  ∀ {a d} {D : B1 a d} (F : Full D), 2 ≤ a → 2 ≤ d →
    (∀ J ∈ center D ⊔ LinearMap.range F.toLiftFamily.lift,
      ∀ L ∈ center D ⊔ LinearMap.range F.toLiftFamily.lift, form D J L = 0) →
    ∀ J ∈ center D ⊔ LinearMap.range F.toLiftFamily.lift, Vanish D J →
      (∀ i p, J i p i p = 0) → J = 0

theorem exact_of_unique (h : Uniqueness) : ExactGrid := by
  apply of_lifts
  intro a d ha hd D
  obtain ⟨A,hA⟩ := make ha hd D
  obtain ⟨B⟩ := exchange (fun ha hd D => ⟨(make ha hd D).choose⟩) ha hd D
  let F := combine A B
  have prod := tests F ha hd hA
  exact ⟨⟨Special.projections D (by omega) (by omega) 0, F.toLiftFamily.lift,
    F.toLiftFamily.recover (by omega), F.toLiftFamily.caps, prod, h F ha hd prod⟩⟩

theorem cr_of_unique (h : Uniqueness) {a d n : ℕ} (ha : 0 < a) (hd : 0 < d) (hn : 0 < n) :
    cr (2*a) (2*d) n = H (2*a) (2*d) n := two_even (exact_of_unique h) ha hd hn

#print axioms exact_of_unique
#print axioms cr_of_unique
end
end Harborth.TwoEven47.Positive
