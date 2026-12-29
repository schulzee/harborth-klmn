import TwoEven47BridgeLift
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 Finset
noncomputable section
variable {a b j i : ℕ} {G : B1 a b} {T U V : Tail a b} {D : Poly a b}
set_option maxHeartbeats 1000000

def capA (a b : ℕ) : Pred := fun x y s t =>
  x+s+2 ≤ 2*a ∧ y+t+2 ≤ 2*b ∧ x+t+3 ≤ a+b ∧ y+s+2 ≤ a+b
def capB (a b : ℕ) : Pred := fun x y s t =>
  x+s+2 ≤ 2*a ∧ y+t+2 ≤ 2*b ∧ x+t+2 ≤ a+b ∧ y+s+3 ≤ a+b

def rim (a b : ℕ) : Pred := fun _ _ s t => s+1=a ∨ t+1=b
def gapA (a b : ℕ) : Pred := fun x y s t => x+1=a ∧ s+1=a ∧ y+1<b ∧ t+1<b
def gapB (a b : ℕ) : Pred := fun x y s t => y+1=b ∧ t+1=b ∧ x+1<a ∧ s+1<a

structure Row (G : B1 a b) (R C : Pred) (T : Tail a b) (Z : Poly a b) : Prop where
  reg : Regular G T
  edge : ∀ i, 0 < i → T.e i ∈ span a b (rim a b)
  diff : T.r 0 + Z ∈ span a b R
  caps : Z ∈ span a b C
  bound : T.r 0 ∈ span a b C
  source : Z ∈ span a b (fun x y _ _ => x+1<a ∧ y+1<b)

theorem finite_regular {f : ℕ → Poly a b} {z : ℕ → Ordered.Slot a b}
    (eq : ∀ i, i ≤ j → tab (f i) = z i)
    (size : ∀ i, i ≤ j → f i ∈ span a b (dim a b i))
    (ok : ∀ i, i ≤ j → ∀ x y s t, tbox a b i x y s t →
      Positive.M G (Ordered.wz a b * Positive.tail j i z * Ordered.mono ⟨y,x,t,s⟩) = 0) :
    Regular G (finiteTail j f) := by
  constructor
  · intro i; simp only [finiteTail]; split
    · exact size i ‹_›
    · exact Submodule.zero_mem _
  · intro i E he
    by_cases hi : i ≤ j
    · apply span_test he
      intro x y s t ht
      change Positive.M G (tab _) = 0
      rw [map_mul tab,map_mul tab,tab_wz,tab_finite eq,tab_mono]
      exact ok i hi _ _ _ _ ht
    · simp [finiteTail,show j+1-i = 0 by omega]

end
end Harborth.TwoEven47.Inject
