import ThreeOdd47TransferBounds

/-! R96 §10. Support of the remainder and quotient. -/
namespace Harborth.ThreeOdd47.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

variable {G : B1 a b 1} {S : System a b}

theorem low_mem (ha : 2 ≤ a) (hb : 2 ≤ b) (H : Lift G S ∨ Central G S)
    (hx : xi ∣ S.J) (hy : eta ∣ S.J) (i : ℕ) :
    low (S.r i) ∈ span a b (trim a b i) := by
  have p : px 0 (S.r i) ∈ span a b (fun x y s _ => s = 0 ∧
      x+i < 2*a ∧ i ≤ a ∧ y+i ≤ b) := by
    apply span_map (px 0) (r_mem H i)
    intro x y s t h
    rw [px,onMono_apply]; apply mono_mem; unfold shape at h; omega
  have p' : px 0 (S.r i) ∈ span a b (fun _ _ _ t => t ≤ b-1) :=
    span_iff.mpr (degreeOf_le_iff.mp (deg_px H hx i))
  have q : py 0 (S.r i) ∈ span a b (fun x y s t => t = 0 ∧
      y+i < 2*b ∧ i ≤ b ∧ x+i ≤ a ∧ x+s+i < 2*a) := by
    apply span_map (py 0) (r_mem H i)
    intro x y s t h
    rw [py,onMono_apply]; apply mono_mem; unfold shape at h; omega
  have q' : py 0 (S.r i) ∈ span a b (fun _ _ s _ => s ≤ a-1) :=
    span_iff.mpr (degreeOf_le_iff.mp (deg_py H hy i))
  have q₂ : py (b-1) (S.r i) ∈ span a b (fun x y s t =>
      trim a b i x y s t ∧ x+s+i < 2*a) := by
    rw [← py_base]
    apply span_map _ (span_both q q')
    intro x y s t h
    rw [py,onMono_apply]; apply mono_mem; unfold trim; omega
  unfold low
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ (span_mono (fun _ _ _ _ h => h.1) q₂)) ?_
  · rw [← px_base]
    apply span_map _ (span_both p p')
    intro x y s t h
    rw [px,onMono_apply]; apply mono_mem; unfold trim; omega
  · apply span_map _ q₂
    intro x y s t h
    rw [px,onMono_apply]; apply mono_mem; unfold trim at *; omega

theorem degree_wz (i : Fin 4) : degreeOf i (wz : Poly a b) = 1 := by
  have nx : (xi : Poly a b) ≠ 0 := left_ne_zero_of_mul wz_ne
  have ny : (eta : Poly a b) ≠ 0 := right_ne_zero_of_mul wz_ne
  rw [show (wz : Poly a b) = xi * eta by rfl,degreeOf_mul_eq nx ny]
  unfold xi eta
  have off (j k : Fin 4) (hj : i ≠ j) (hk : i ≠ k) :
      degreeOf i (X j + X k : Poly a b) = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact (degreeOf_add_le _ _ _).trans (by simp [degreeOf_X_of_ne,hj,hk])
  have on' (i j : Fin 4) (hj : i ≠ j) :
      degreeOf i (X i + X j : Poly a b) = 1 := by
    have lt : degreeOf i (X j : Poly a b) < degreeOf i (X i : Poly a b) := by
      rw [degreeOf_X_of_ne (by grind),degreeOf_X_self]; decide
    rw [degreeOf_add_eq_of_degreeOf_lt lt,degreeOf_X_self]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  rcases hi with rfl|rfl|rfl|rfl
  · rw [on' 0 2 (by decide),off 1 3 (by decide) (by decide)]
  · rw [on' 1 3 (by decide),off 0 2 (by decide) (by decide)]
  · rw [add_comm (X 0),on' 2 0 (by decide),off 1 3 (by decide) (by decide)]
  · rw [add_comm (X 1),on' 3 1 (by decide),off 0 2 (by decide) (by decide)]

theorem quotient_bound (h : wz*f ∈ span a b P) (m : Fin 4 →₀ ℕ) (hm : m ∈ f.support)
    (i : Fin 4) (k : ℕ) (bound : ∀ n : Fin 4 →₀ ℕ,
      P (n 0) (n 1) (n 2) (n 3) → n i ≤ k) : m i < k := by
  have nf : f ≠ 0 := by rintro rfl; simp at hm
  have d : degreeOf i (wz*f) ≤ k :=
    degreeOf_le_iff.mpr fun n hn => bound n (span_iff.mp h _ hn)
  rw [degreeOf_mul_eq wz_ne nf,degree_wz] at d
  have := degreeOf_le_iff.mp (le_refl (degreeOf i f)) m hm
  omega

#print axioms low_mem
#print axioms quotient_bound
end
end Harborth.ThreeOdd47.Slot.Transfer
