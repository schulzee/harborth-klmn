import PoleCoefficientsDiagonal
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d i L : ℕ}
    (D : Data K (2*a+1) (2*d)) {W : Func K}

def ordered (n : ℕ) : Tournament (Fin n) where
  adj i j := if i < j then 1 else 0
  irrefl i := by simp
  complete i j ne := by
    rcases lt_or_gt_of_ne ne with h|h
    · simp [h,not_lt_of_ge h.le]
    · simp [h,not_lt_of_ge h.le]

lemma no_diagonal (hd : 1 ≤ d) (w : W ∈ Loose a d L (i+1)) (sy : EvenStage.flip W = W)
    (z : ∀ j s, W (D.u j) s (D.u j) s = 0) (p : Index a d) : probe D p p W = 0 := by
  obtain ⟨f,e⟩ := p
  let B : Tri K (2*d) := fun r t => probe D (r,e) (t,e) W
  have sym : Tri.Sym B := fun r t => by unfold B; rw [← probe_flip D w (t,e) (r,e),sy]
  have bound : Tri.Bound B := by
    intro r t nz
    have h := probe_caps D w (r,e) (t,e) nz
    simp only [LeftCaps] at h; omega
  have zero (j) : Tri.value B (D.u j) (D.u j) = 0 := by
    exact Tri.diagonal_coeff D.hx (tri_sym D w sy (D.u j)) (ordered _)
      (fun s => by rw [tri_eval D w,z]) e
  exact Tri.diagonal_coeff D.hu sym (ordered _)
    (Tri.diagonal_polynomial D.hu (by omega) bound zero) f

include D in
lemma reassemble (hd : 1 ≤ d) (w : W ∈ Loose a d L (i+1)) (sy : EvenStage.flip W = W)
    (z : ∀ j s, W (D.u j) s (D.u j) s = 0) :
    W ∈ Alternating a d L (i+1) := by
  let rank := Fintype.equivFin (Index a d)
  let S := fun p q => if rank p < rank q then probe D p q W • mon p q else (0 : Func K)
  have split (p q) : probe D p q W • mon p q = S p q + (if rank q < rank p then
      probe D q p W • mon p q else 0) := by
    rcases lt_trichotomy (rank p) (rank q) with h|h|h
    · simp [S,h,not_lt_of_ge h.le]
    · obtain rfl := rank.injective h
      simp [S,no_diagonal D hd w sy z]
    · simp only [S,if_pos h,if_neg (not_lt_of_ge h.le),zero_add]
      rw [← probe_flip D w p q,sy]
  rw [reconstruct D w]
  simp_rw [split]
  simp only [sum_add_distrib]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply Submodule.sum_mem
  intro p _
  rw [← sum_add_distrib]
  apply Submodule.sum_mem
  intro q _
  unfold S
  by_cases h : rank p < rank q
  · rw [if_pos h,if_pos h,← smul_add]
    by_cases ne : probe D p q W = 0
    · simp [ne]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,_,_,_,full_caps D w sy p q ne,rfl⟩)
  simp [h]

#print axioms reassemble
end
end Harborth.PoleCoefficients
