import Published567Chords
namespace Harborth.Arc.Disks
open Harborth.Upper

private theorem coordinate (p q : Point) :
    ∃ f : Point → ℝ, Continuous f ∧ Set.InjOn f (segment ℝ p q) ∧
      ∀ x y t, f (Upper.line x y t) = (1-t) * f x + t * f y := by
  by_cases h : p.1 = q.1
  · refine ⟨Prod.snd,continuous_snd,?_,by intros; simp [Upper.line]⟩
    intro x hx y hy eq
    obtain ⟨s,_,_,rfl⟩ := segment_line.mp hx
    obtain ⟨t,_,_,rfl⟩ := segment_line.mp hy
    exact Prod.ext (by simp [Upper.line,h]; ring) eq
  · refine ⟨Prod.fst,continuous_fst,?_,by intros; simp [Upper.line]⟩
    intro x hx y hy eq
    obtain ⟨s,_,_,rfl⟩ := segment_line.mp hx
    obtain ⟨t,_,_,rfl⟩ := segment_line.mp hy
    have st : s = t := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr h)
      simp only [Upper.line] at eq
      linarith
    rw [st]

theorem subsegment {g : unitInterval → Point} {a b : unitInterval} {p q : Point}
    (cont : Continuous g) (ab : a ≤ b)
    (sub : g '' Set.Icc a b ⊆ segment ℝ p q) :
    segment ℝ (g a) (g b) ⊆ g '' Set.Icc a b := by
  obtain ⟨f,cf,inj,lin⟩ := coordinate p q
  intro z hz
  have mem := (convex_segment p q).segment_subset
    (sub ⟨a,Set.left_mem_Icc.mpr ab,rfl⟩) (sub ⟨b,Set.right_mem_Icc.mpr ab,rfl⟩) hz
  have hit : f z ∈ (f ∘ g) '' Set.Icc a b := by
    obtain ⟨t,lo,hi,rfl⟩ := segment_line.mp hz
    rw [lin]
    rcases le_total (f (g a)) (f (g b)) with h|h
    · apply intermediate_value_Icc ab (cf.comp cont).continuousOn
      simp only [Set.mem_Icc,Function.comp_apply]
      constructor <;> nlinarith
    · apply intermediate_value_Icc' ab (cf.comp cont).continuousOn
      simp only [Set.mem_Icc,Function.comp_apply]
      constructor <;> nlinarith
  obtain ⟨u,hu,eq⟩ := hit
  exact ⟨u,hu,inj (sub ⟨u,hu,rfl⟩) mem eq⟩

#print axioms subsegment
end Harborth.Arc.Disks
