import UpperGeneric

namespace Harborth.Arc
open Harborth.Upper

/-- Last contact with the radius-r sphere, even if the path reenters the ball. -/
theorem cut (f : unitInterval → Point) (hf : Continuous f) {r : ℝ}
    (hr : 0 < r) (hd : r < dist (f 1) (f 0)) :
    ∃ t : unitInterval, dist (f t) (f 0) = r ∧
      ∀ u : unitInterval, t < u → r < dist (f u) (f 0) := by
  let d := fun u => dist (f u) (f 0)
  have hc : Continuous d := hf.dist continuous_const
  have hit (u : unitInterval) (hu : d u ≤ r) : ∃ v : unitInterval, u ≤ v ∧ d v = r := by
    have h1 : u ≤ 1 := unitInterval.le_one u
    obtain ⟨v, hv, eq⟩ := intermediate_value_Icc h1 hc.continuousOn
      (show r ∈ Set.Icc (d u) (d 1) from ⟨hu,hd.le⟩)
    exact ⟨v,hv.1,eq⟩
  obtain ⟨v,_,hv⟩ := hit 0 (by simpa [d] using hr.le)
  have compact : IsCompact {u | d u = r} := (isClosed_eq hc continuous_const).isCompact
  obtain ⟨t, ht, max_t⟩ := compact.exists_isGreatest ⟨v,hv⟩
  refine ⟨t,ht,?_⟩
  intro u htu
  by_contra! hu
  obtain ⟨w,huw,hw⟩ := hit u hu
  exact (htu.trans_le huw).not_ge (max_t hw)

/-- A radial spoke reaches its prescribed radius only at the outer endpoint. -/
theorem spoke_hits {p q z : Point} {r : ℝ} (hr : 0 < r) (h : dist q p = r)
    (hz : z ∈ _root_.segment ℝ p q) (hd : r ≤ dist z p) : z = q := by
  rw [segment_eq_image'] at hz
  obtain ⟨θ, ⟨h0,h1⟩, rfl⟩ := hz
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0,
    ← dist_eq_norm, h] at hd
  have eq : θ = 1 := le_antisymm h1 ((mul_le_mul_iff_left₀ hr).mp (by simpa using hd))
  simp [eq]

#print axioms cut
#print axioms spoke_hits
end Harborth.Arc
