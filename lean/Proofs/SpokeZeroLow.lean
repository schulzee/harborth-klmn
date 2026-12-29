import SpokeBasis

namespace Harborth.BasePaper.Spoke
open Harborth.ParallelSmallOdd Harborth.Upper
noncomputable section
variable {a d h : ℕ} {K : Type} [Field K]

def low (F : Index a d h → Index a d h → K) (r s x y : K) :=
  ∑ p, ∑ q, if p.k ≤ h ∧ q.k ≤ h then F p q * (r ^ p.j * x ^ p.k) * (s ^ q.j * y ^ q.k) else 0

theorem low_eq (F : Index a d h → Index a d h → K) (r s x y : K) :
    low F r s x y = ∑ p, ∑ q, F p q * e0 p r x * e0 q s y := by
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  unfold e0
  split_ifs <;> simp_all

theorem matrix_meets [CharP K 2] {l m n : ℕ} (D : TripArc.Stars l m n)
    (i j : Fin n) (u v : Fin l ⊕ Fin m)
    (e : u = v ∨ D.matrix K (Pencil.starC i u) (Pencil.starC j v) ≠ 0) :
    Pencil.Meets D (Pencil.starC i u) (Pencil.starC j v) := by
  rcases e with rfl|e
  · left
    cases u <;> simp [Pencil.starC,Upper.Separate,ends]
  by_cases sep : Upper.Separate (Pencil.starC i u) (Pencil.starC j v)
  · right
    rw [D.matrix_free sep] at e
    intro z
    exact e (by rw [z,Nat.cast_zero])
  · exact .inl sep

end
end Harborth.BasePaper.Spoke
