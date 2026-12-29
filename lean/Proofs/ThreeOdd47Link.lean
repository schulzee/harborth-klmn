import ThreeOdd47Xi
namespace Harborth.ThreeOdd47.Mixed
open Harborth.Even47 (F weight)
open Finset Polynomial Harborth.EvenStage.Positive.Filtration
open Harborth.BasePaper.Pencil (starC)
noncomputable section
variable {a d n l m j t : ℕ} (B : B1 a d n) (b : Fin n) {u : Fin n → K a d}
def gap (u : Fin n → K a d) (f : Box l m (a+d+1) → (K a d)[X])
    (p : O a) (q : O d) (e h : ℕ) :=
  xi B b u (.inl p) e h (corner u f p q) + xi B b u (.inr q) e h (corner u f p q)

theorem gap_eq (hy : Function.Injective u) {f : Box l m (a+d+1) → (K a d)[X]}
    (hf : f ∈ Harborth.EvenStage.Positive.Filtration.box (K a d) _ t)
    (p : O a) (q : O d) (z : T a d)
    (van : ∀ c r, r ≠ z → B.bit (.inl (p,q)) (starC c r) = 1 → corner u f p q c r = 0)
    {e h : ℕ} (he : e < n-t) (hh : h < a+d+1) :
    gap B b u f p q e h = lam z ^ h * gap B b u f p q e 0 := by
  unfold gap
  rw [triangle_zero B b hy hf p q he hh,triangle_zero B b hy hf p q he (show 0 < a+d+1 by omega)]
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun r _ => ?_
  by_cases ez : r = z
  · subst r
    ring
  rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide)
      (B.bit (.inl (p,q)) (starC c r)) with h|h
  · simp [entry,h]
  simp [van c r ez h]

theorem gapA (hy : Function.Injective u) {f : Box (a+1-j) (d-j) (a+d+1) → (K a d)[X]}
    (hf : f ∈ space u (localA (RingHom.id _) B j) t) (p : O a) (q : O d)
    {e h : ℕ} (he : e < n-t) (hh : h < a+d+1) :
    gap B b u f p q e h = lam (.inr q) ^ h * gap B b u f p q e 0 := by
  refine gap_eq B b hy (mem_space.mp hf).1 p q _ ?_ he hh
  intro c r hn hr
  obtain ⟨hs,hz⟩ := (mem_space.mp hf).2 c
  by_cases g : r = .inl p
  · subst r; exact vanA _ hz p q
  exact hs p q r g hn hr

theorem gapB (hy : Function.Injective u) {f : Box (a-j) (d+1-j) (a+d+1) → (K a d)[X]}
    (hf : f ∈ space u (localB (RingHom.id _) B j) t) (p : O a) (q : O d)
    {e h : ℕ} (he : e < n-t) (hh : h < a+d+1) :
    gap B b u f p q e h = lam (.inl p) ^ h * gap B b u f p q e 0 := by
  refine gap_eq B b hy (mem_space.mp hf).1 p q _ ?_ he hh
  intro c r hn hr
  obtain ⟨hs,hz⟩ := (mem_space.mp hf).2 c
  by_cases g : r = .inr q
  · subst r; exact vanB _ hz p q
  exact hs p q r hn g hr

#print axioms gapA
#print axioms gapB
end
end Harborth.ThreeOdd47.Mixed

