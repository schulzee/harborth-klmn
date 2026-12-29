import OddTwoStarDetect
import SpokeEvenPairing
import Mathlib.Data.Fin.Tuple.Sort
namespace Harborth.EvenStage.OddTwo.Star
open Harborth.Upper Harborth.BasePaper.Spoke Harborth.BasePaper.Pencil
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {l m n : ℕ}

omit [CharP K 2] in
lemma ordered_of_sort {I : Type} [LinearOrder I] (f : Fin n → I) (hi : Function.Injective f)
    (M : Fin n → Fin n → K) (g : ∀ i j, i ≠ j → M i j = if f i < f j then 1 else 0) :
    Ordered M := by
  let o := Tuple.sort f
  have u : StrictMono (f ∘ o) := (Tuple.monotone_sort f).strictMono_of_injective (hi.comp o.injective)
  refine ⟨o, fun i j ne => ?_⟩
  simp only [g _ _ (o.injective.ne ne),show f (o i) < f (o j) ↔ i < j from u.lt_iff_lt]

variable (D : TripArc.Stars l m n) (s : Fin l → K) (u : Fin m → K)
  (hs : Function.Injective s) (hu : Function.Injective u)

theorem col_order (c : Fin m) :
    Ordered (fun p q => (evenData D s u hs hu).matrix p c q c) := by
  apply ordered_of_sort (fun p => D.order (.inr (.inl c)) (.inl p))
  · intro i j e; by_contra ne
    exact D.distinct _ _ _ (by simp [color]) (by simp [color]) (by simp [ne]) e
  intro i j ne
  rw [evenData_matrix,star_order D (v:=.inr (.inl c)) (Or.inr rfl) (Or.inr rfl) (by simp [ne])]
  simp [other,ends]

theorem row_order (r : Fin l) :
    Ordered (fun i j => (evenData D s u hs hu).matrix r i r j) := by
  apply ordered_of_sort (fun i => D.order (.inl r) (.inr (.inl i)))
  · intro i j e; by_contra ne
    exact D.distinct _ _ _ (by simp [color]) (by simp [color]) (by simp [ne]) e
  intro i j ne
  rw [evenData_matrix,star_order D (v:=.inl r) (Or.inl rfl) (Or.inl rfl) (by simp [ne])]
  simp [other,ends]

#print axioms col_order
#print axioms row_order
end
end Harborth.EvenStage.OddTwo.Star
