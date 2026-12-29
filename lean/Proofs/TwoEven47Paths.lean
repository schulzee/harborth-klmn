import TwoEven47Charges
import Even47Grid

/-! The two alternating paths of #258 Theorem 8, including the
unpaired evaluation in odd outer size. Equalities use a scale of eight. -/
namespace Harborth.TwoEven47
open Finset Even47
variable {a d n : ℕ}

theorem levels (G : B1 a d) (r : ℕ) :
    ∑ t ∈ range r, (sigma G (t+1) : ℤ) ≤ ∑ j ∈ Icc 1 (min a d-1), (sigma G j : ℤ) := by
  let u := (range r).image (fun t => t+1)
  let S := Icc 1 (min a d-1)
  have e : ∑ t ∈ range r, (sigma G (t+1) : ℤ) = ∑ j ∈ u, (sigma G j : ℤ) :=
    (sum_image (f:=fun j => (sigma G j : ℤ)) (by intro x _ y _ h; dsimp at h; omega)).symm
  rw [e,← sum_subset (inter_subset_left (s₁:=u) (s₂:=S)) (by
    intro j hj h
    obtain ⟨t,_,rfl⟩ := mem_image.mp hj
    have h' : t+1 ∉ S := fun ht => h (mem_inter.mpr ⟨mem_image.mpr ⟨t,by assumption,rfl⟩,ht⟩)
    simp only [S,mem_Icc] at h'
    rw [sigma_zero G _ (by omega),Nat.cast_zero])]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (by intros; positivity)

noncomputable def tail (G : B1 a d) := ∑ j ∈ Icc 1 (min a d-1), (sigma G j : ℤ)

structure Moves (G : B1 a d) (n : ℕ) (m : ℕ → ℤ) (b : ℕ → ℕ → ℤ) : Prop where
  stop : ∀ l, b l 0 = 0
  eval : ∀ l ω, ω < n/2 → b l (ω+1) ≤ sigma G l + b l ω
  diag : ∀ l t, t < n/2 → b l (n/2-t) ≤ cost n m t + b (l+1) (n/2-t)

variable {G : B1 a d} {m : ℕ → ℤ} {b : ℕ → ℕ → ℤ}

theorem diag_first (h : Moves G n m b) :
    b 0 (n/2) ≤ tail G + ∑ t ∈ range (n/2), cost n m t := by
  let f := fun t => b t (n/2-t)
  have step (t : ℕ) (ht : t ∈ range (n/2)) :
      f t - f (t+1) ≤ (sigma G (t+1) : ℤ) + cost n m t := by
    rw [mem_range] at ht
    have u := h.eval (t+1) (n/2-(t+1)) (by omega)
    rw [show n/2-(t+1)+1 = n/2-t by omega] at u
    unfold f
    linarith only [u,h.diag t t ht]
  have e := sum_le_sum step
  rw [sum_range_sub',sum_add_distrib] at e
  simp only [f,tsub_zero,tsub_self,h.stop] at e
  exact e.trans (add_le_add_left (levels G _) _)

theorem eval_first (h : Moves G n m b) :
    b 0 (n/2) ≤ sigma G 0 + tail G + (∑ t ∈ range (n/2), cost n m t) - cost n m 0 := by
  let f := fun t => b t (n/2-t)
  have step (t : ℕ) (ht : t ∈ range (n/2)) :
      f t - f (t+1) ≤ (sigma G t : ℤ) + cost n m (t+1) := by
    rw [mem_range] at ht
    have u := h.eval t (n/2-(t+1)) (by omega)
    rw [show n/2-(t+1)+1 = n/2-t by omega] at u
    unfold f
    by_cases q : t+1 < n/2
    · linarith only [u,h.diag t (t+1) q]
    have z : cost n m (t+1) = 0 := by
      apply sum_eq_zero
      intro e he
      rw [mem_range] at he
      exact mul_eq_zero_of_left (by unfold charge; omega) _
    rw [show n/2-(t+1)=0 by omega,h.stop] at u ⊢
    rw [z]; omega
  have e := sum_le_sum step
  rw [sum_range_sub',sum_add_distrib] at e
  simp only [f,tsub_zero,tsub_self,h.stop] at e
  have z : cost n m (n/2) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    exact mul_eq_zero_of_left (by unfold charge; omega) _
  have p := sum_range_succ' (cost n m) (n/2)
  rw [sum_range_succ,z] at p
  have q := sum_range_succ' (fun i => (sigma G i : ℤ)) (n/2)
  rw [sum_range_succ] at q
  unfold tail
  linarith only [e,p,q,levels G (n/2),Int.natCast_nonneg (sigma G (n/2))]

#print axioms diag_first
#print axioms eval_first
end Harborth.TwoEven47
