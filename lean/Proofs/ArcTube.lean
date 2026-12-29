import UpperGeneric

open Filter Topology
namespace Harborth.Arc

local notation "P" => ℝ × ℝ

/-- A common positive separation for finitely many disjoint compact pairs. -/
theorem gap {I : Type} [Fintype I] (A B : I → Set P)
    (ca : ∀ i, IsCompact (A i)) (cb : ∀ i, IsCompact (B i))
    (R : I → I → Prop) (h : ∀ i j, R i j → Disjoint (A i) (B j)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i j, R i j → ∀ a ∈ A i, ∀ b ∈ B j, 10*ε < dist a b := by
  have near : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i j, R i j →
      ∀ a ∈ A i, ∀ b ∈ B j, 10*ε < dist a b := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : R i j
    · by_cases ne : ((A i) ×ˢ (B j)).Nonempty
      · obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hm⟩ :=
          ((ca i).prod (cb j)).exists_isMinOn ne (continuous_fst.dist continuous_snd).continuousOn
        have pos : 0 < dist x y := dist_pos.mpr (by
          rintro rfl
          exact Set.disjoint_left.mp (h i j hij) hx hy)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < dist x y / 10 by positivity))]
          with ε hε _ a ha b hb
        change ε < dist x y / 10 at hε
        exact lt_of_lt_of_le (show 10*ε < dist x y by linarith) (hm (show (a,b) ∈ (A i) ×ˢ (B j) from ⟨ha,hb⟩))
      · exact Eventually.of_forall fun _ _ a ha b hb => (ne ⟨(a,b),ha,hb⟩).elim
    · exact Eventually.of_forall fun _ hr => (hij hr).elim
  exact (eventually_mem_nhdsWithin.and near).exists

/-- Keep the same barycentric coordinates after moving the endpoints. -/
theorem nearSegment {p q p' q' z : P} {ε : ℝ} (hp : dist p' p < ε)
    (hq : dist q' q < ε) (hz : z ∈ _root_.segment ℝ p' q') :
    ∃ w ∈ _root_.segment ℝ p q, dist z w < ε := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hz
  refine ⟨a • p + b • q, ⟨a,b,ha,hb,hab,rfl⟩, ?_⟩
  have hx : p' - p ∈ Metric.ball (0 : P) ε := by
    simpa [Metric.mem_ball, dist_eq_norm] using hp
  have hy : q' - q ∈ Metric.ball (0 : P) ε := by
    simpa [Metric.mem_ball, dist_eq_norm] using hq
  have hm := convex_ball (0 : P) ε hx hy ha hb hab
  rw [Metric.mem_ball, dist_zero_right, smul_sub, smul_sub, sub_add_sub_comm] at hm
  rwa [dist_eq_norm]

end Harborth.Arc
