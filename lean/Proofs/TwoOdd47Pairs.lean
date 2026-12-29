import TwoOdd47Defs
import ThreeOdd47Quotient

/-! R98 §4. Equal-diagonal pairs at one outer vertex. -/
namespace Harborth.TwoOdd47
open Harborth.ThreeOdd47 Harborth.ThreeOdd47.Mixed Module
noncomputable section
variable {a b n : ℕ}
abbrev PairIndex (a b j : ℕ) := SideA a b j ⊕ SideB a b j

def pairs (G : B1 a b n) (j : ℕ) (c : Fin n) :
    Submodule (K a b) (PairIndex a b j → K a b) where
  carrier := {f | (f ∘ Sum.inl) ∈ localA (RingHom.id _) G j c ∧
    (f ∘ Sum.inr) ∈ localB (RingHom.id _) G j c ∧
    traceA (K a b) a b j (f ∘ Sum.inl) = traceB (K a b) a b j (f ∘ Sum.inr)}
  zero_mem' := ⟨Submodule.zero_mem _,Submodule.zero_mem _,by simp⟩
  add_mem' := by
    rintro f g ⟨x,y,z⟩ ⟨u,v,w⟩
    refine ⟨Submodule.add_mem _ x u,Submodule.add_mem _ y v,?_⟩
    change traceA _ a b j (f ∘ Sum.inl + g ∘ Sum.inl) = traceB _ a b j (f ∘ Sum.inr + g ∘ Sum.inr)
    rw [map_add,map_add,z,w]
  smul_mem' := by
    rintro r f ⟨x,y,z⟩
    refine ⟨Submodule.smul_mem _ r x,Submodule.smul_mem _ r y,?_⟩
    change traceA _ a b j (r • (f ∘ Sum.inl)) = traceB _ a b j (r • (f ∘ Sum.inr))
    rw [map_smul,map_smul,z]

def s (G : B1 a b n) (j : ℕ) : ℤ := finrank (K a b) ↥(⨆ c, pairs G j c)

def PairBound : Prop := ∀ {a b n : ℕ}, 2 ≤ a → 2 ≤ b → ∀ (G : B1 a b n) (v : Fin n)
    (j : ℕ), j < min a b → s G j ≤ (sigmaA G v (j+1) : ℤ) + sigmaB G v (j+1)

end
end Harborth.TwoOdd47
