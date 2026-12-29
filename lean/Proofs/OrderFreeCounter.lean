import OrderFreeRank
import OrderFreeLabels
import HankelGeometry

/-! Corollary 9(b) of card #200. Coordinates are (column,row), so K₆₇,₆₆
uses a bipartite drawing with the columns listed first. -/
namespace Harborth.OrderFree
open Finset Module
noncomputable section
variable {n : ℕ}

def firstAxis {N : ℕ} (b : Fin N) : Axis N := ⟨Iic b, b⟩

def columns (hn : 33 ≤ n) : Axis (2*n) := firstAxis ⟨n-1,by omega⟩
def rows (n : ℕ) : Axis (2*n+1) := firstAxis ⟨n,by omega⟩

theorem columns_size (hn : 33 ≤ n) : (columns hn).side.card = n := by
  simp only [columns,firstAxis,Fin.card_Iic]; omega

theorem rows_size (n : ℕ) : (rows n).side.card = n+1 := Fin.card_Iic _

def Failure (n : ℕ) (hn : 33 ≤ n) : Prop :=
  (∃ D : Bip.Drawing (2*n) (2*n+1), ∀ e f, Bip.meet D e f ↔ Cross (columns hn) (rows n) e f) ∧
  ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (_ : Algebra (ZMod 2) K)
    (w : Fin (2*n) ⊕ Fin (2*n+1) → K),
    AlgebraicIndependent (ZMod 2) w ∧
    1837 ≤ finrank K (system (columns hn) (rows n) (w ∘ Sum.inl) (w ∘ Sum.inr) n (n+1)) ∧
    ∃ c : Coeff K n, c ≠ 0 ∧ c ∈ system (columns hn) (rows n) (w ∘ Sum.inl) (w ∘ Sum.inr) n (n+1)

theorem counterexample (hn : 33 ≤ n) : Failure n hn := by
  obtain ⟨K,field,ch,alg,w,hw⟩ := exists_labels (2*n) (2*n+1)
  have lower := odd_failure (columns hn) (w ∘ Sum.inl) (rows n) (w ∘ Sum.inr) hn
    (columns_size hn) (rows_size n) (hw.comp _ Sum.inl_injective) (hw.comp _ Sum.inr_injective)
  refine ⟨axis_drawing _ _,K,field,ch,alg,w,hw,lower,?_⟩
  let S := system (columns hn) (rows n) (w ∘ Sum.inl) (w ∘ Sum.inr) n (n+1)
  have h : 0 < finrank K S := lt_of_lt_of_le (by decide) lower
  have : Nontrivial S := Module.finrank_pos_iff.mp h
  obtain ⟨c,hc⟩ := exists_ne (0 : S)
  exact ⟨c.val,fun he => hc (Subtype.ext he),c.property⟩

theorem counterexample_67_66 : Failure 33 (by decide) := counterexample (by decide)

#print axioms counterexample
#print axioms counterexample_67_66
end
end Harborth.OrderFree
