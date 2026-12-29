import UpperGeneric

namespace Harborth.Arc

/-- Subdivide all tails at the same number of equal parameter steps. The
    affine change of variables includes the degenerate case cut = 1. -/
theorem sample {E : Type} [Fintype E] (f : E → unitInterval → ℝ × ℝ)
    (hf : ∀ e, Continuous (f e)) (cut : E → unitInterval) {ε : ℝ} (h : 0 < ε) :
    ∃ (N : ℕ) (p : E → Fin (N+1) → ℝ × ℝ), 0 < N ∧
      (∀ e, p e 0 = f e (cut e)) ∧ (∀ e, p e (Fin.last N) = f e 1) ∧
      (∀ e i, p e i ∈ f e '' Set.Ici (cut e)) ∧
      (∀ e (i : Fin N), dist (p e i.castSucc) (p e i.succ) < ε) := by
  let tail (e : E) (u : unitInterval) : unitInterval :=
    ⟨(cut e : ℝ) + (1 - (cut e : ℝ)) * (u : ℝ), by
      have hc := sub_nonneg.mpr (cut e).property.2
      exact ⟨add_nonneg (cut e).property.1 (mul_nonneg hc u.property.1),
        by linarith [mul_le_mul_of_nonneg_left u.property.2 hc]⟩⟩
  let F (u : unitInterval) (e : E) := f e (tail e u)
  have hF : Continuous F := by
    apply continuous_pi
    intro e
    exact (hf e).comp (show Continuous (tail e) from
      Continuous.subtype_mk (by fun_prop) _)
  obtain ⟨δ,hδ,step⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hF) ε h
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  let N := n+1
  have hN : 0 < N := Nat.succ_pos _
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  let t (i : Fin (N+1)) : unitInterval :=
    ⟨(i.val : ℝ) / N, by
      refine ⟨by positivity, (div_le_one hp).mpr ?_⟩
      exact_mod_cast Nat.le_of_lt_succ i.isLt⟩
  refine ⟨N, fun e i => F (t i) e, hN, ?_, ?_, ?_, ?_⟩
  · intro e
    apply congrArg (f e)
    apply Subtype.ext
    change (cut e : ℝ) + (1 - (cut e : ℝ)) * ((0:ℕ) / (N:ℝ)) = _
    simp
  · intro e
    apply congrArg (f e)
    apply Subtype.ext
    change (cut e : ℝ) + (1 - (cut e : ℝ)) * ((N:ℝ) / N) = 1
    rw [div_self (ne_of_gt hp)]
    ring
  · intro e i
    exact ⟨tail e (t i), show (cut e : ℝ) ≤ (tail e (t i) : ℝ) from
      le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (cut e).property.2) (t i).property.1), rfl⟩
  · intro e i
    refine lt_of_le_of_lt (dist_le_pi_dist (F (t i.castSucc)) (F (t i.succ)) e) (step ?_)
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(i.castSucc.val : ℝ)/N - (i.succ.val : ℝ)/N| < δ
    rw [Fin.val_castSucc, Fin.val_succ, Nat.cast_add i.val 1, Nat.cast_one, ← sub_div]
    rw [show (i.val : ℝ) - (i.val + 1) = -1 by ring, neg_div, abs_neg,
      abs_of_pos (one_div_pos.mpr hp)]
    simpa [N] using hn

#print axioms sample
end Harborth.Arc
