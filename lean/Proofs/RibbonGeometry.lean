import Ribbon

namespace Harborth.Ribbon.Segment
noncomputable section

/-- Proper transverse intersection of two affine graphs at an interior point. -/
def Proper (e f : Segment) : Prop :=
  ∃ x, (e.l < x ∧ x < e.r) ∧ (f.l < x ∧ x < f.r) ∧
    e.y x = f.y x ∧ e.slope ≠ f.slope

theorem cross_iff_proper (e f : Segment) : Cross e f ↔ Proper e f := by
  have hv : ContinuousOn (fun x => e.y x - f.y x) (Set.Icc (lo e f) (hi e f)) := by
    unfold y
    fun_prop
  constructor
  · rintro ⟨h,either⟩
    have ha : ∃ x ∈ Set.Ioo (lo e f) (hi e f), e.y x - f.y x = 0 := by
      rcases either with ⟨a,b⟩|⟨a,b⟩
      · exact intermediate_value_Ioo h.le hv ⟨sub_neg.mpr a,sub_pos.mpr b⟩
      · exact intermediate_value_Ioo' h.le hv ⟨sub_neg.mpr b,sub_pos.mpr a⟩
    obtain ⟨x,⟨l,r⟩,hx⟩ := ha
    obtain ⟨le,lf⟩ := max_lt_iff.mp l
    obtain ⟨re,rf⟩ := lt_min_iff.mp r
    refine ⟨x,⟨le,re⟩,⟨lf,rf⟩,sub_eq_zero.mp hx,?_⟩
    intro equal
    have eq : e.y (lo e f) = f.y (lo e f) := by
      unfold y at *
      rw [equal] at hx ⊢
      linarith
    rcases either with ⟨a,_⟩|⟨a,_⟩
    · exact a.ne eq
    · exact a.ne' eq
  · rintro ⟨x,⟨le,re⟩,⟨lf,rf⟩,hx,ne⟩
    have a : lo e f < x := max_lt le lf
    have b : x < hi e f := lt_min re rf
    have diff (z : ℝ) : e.y z - f.y z = (e.slope-f.slope)*(z-x) := by
      unfold y at *
      linear_combination hx
    refine ⟨a.trans b,?_⟩
    rcases ne.lt_or_gt with n|n
    · right
      exact ⟨sub_pos.mp ((diff _).symm ▸ mul_pos_of_neg_of_neg (sub_neg.mpr n) (sub_neg.mpr a)),
        sub_neg.mp ((diff _).symm ▸ mul_neg_of_neg_of_pos (sub_neg.mpr n) (sub_pos.mpr b))⟩
    · left
      exact ⟨sub_neg.mp ((diff _).symm ▸ mul_neg_of_pos_of_neg (sub_pos.mpr n) (sub_neg.mpr a)),
        sub_pos.mp ((diff _).symm ▸ mul_pos (sub_pos.mpr n) (sub_pos.mpr b))⟩

theorem unique_crossing {e f : Segment} {x x' : ℝ} (hne : e.slope ≠ f.slope)
    (hx : e.y x = f.y x) (hx' : e.y x' = f.y x') : x = x' := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (e.slope-f.slope)*(x-x') = 0 from ?_)).resolve_left (sub_ne_zero.mpr hne)
  unfold y at *
  linear_combination hx - hx'

#print axioms cross_iff_proper
#print axioms unique_crossing
end
end Harborth.Ribbon.Segment
