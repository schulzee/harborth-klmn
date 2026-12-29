import TwoEven47Xi
namespace Harborth.TwoEven47
open Even47 Even47.Cube Finset Polynomial Harborth.EvenStage.Positive.Filtration
open Harborth.BasePaper.Pencil (starC)
noncomputable section
variable {a d n j t : ℕ} (B : Table a d n) (b : Fin n) {y : Fin n → K a d}
def gap (y : Fin n → K a d) (f : Box a d j → (K a d)[X])
    (p : A a) (q : A d) (e h : ℕ) :=
  xi B b y (.inl p) e h (corner y f p q) + xi B b y (.inr q) e h (corner y f p q)

theorem gap_eq (hy : Function.Injective y) {f : Box a d j → (K a d)[X]}
    (hf : f ∈ Harborth.EvenStage.Positive.Filtration.box (K a d) _ t)
    (p : A a) (q : A d) (z : T a d)
    (van : ∀ c r, r ≠ z → B.bit (.inl (p,q)) (starC c r) = 1 → corner y f p q c r = 0)
    {e h : ℕ} (he : e < n-t) (hh : h < a+d) :
    gap B b y f p q e h = lam z ^ h * gap B b y f p q e 0 := by
  unfold gap
  rw [triangle_zero B b hy hf p q he hh,triangle_zero B b hy hf p q he (show 0 < a+d by omega)]
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun r _ => ?_
  by_cases ez : r = z
  · subst r
    ring
  rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide)
      (B.bit (.inl (p,q)) (starC c r)) with h|h
  · simp [entry,h]
  simp [van c r ez h]

theorem gapA (hy : Function.Injective y) {f : Box a d j → (K a d)[X]}
    (hf : f ∈ space y (localA B j) t) (p : A a) (q : A d)
    {e h : ℕ} (he : e < n-t) (hh : h < a+d) :
    gap B b y f p q e h = lam (.inr q) ^ h * gap B b y f p q e 0 := by
  refine gap_eq B b hy (mem_space.mp hf).1 p q _ ?_ he hh
  intro c r hn hr
  obtain ⟨hs,hz⟩ := (mem_space.mp hf).2 c
  by_cases g : r = .inl p
  · subst r; exact vanA hz p q
  exact hs p q r g hn hr

theorem gapB (hy : Function.Injective y) {f : Box a d j → (K a d)[X]}
    (hf : f ∈ space y (localB B j) t) (p : A a) (q : A d)
    {e h : ℕ} (he : e < n-t) (hh : h < a+d) :
    gap B b y f p q e h = lam (.inl p) ^ h * gap B b y f p q e 0 := by
  refine gap_eq B b hy (mem_space.mp hf).1 p q _ ?_ he hh
  intro c r hn hr
  obtain ⟨hs,hz⟩ := (mem_space.mp hf).2 c
  by_cases g : r = .inr q
  · subst r; exact vanB hz p q
  exact hs p q r hn g hr

#print axioms gapA
#print axioms gapB
end
end Harborth.TwoEven47
