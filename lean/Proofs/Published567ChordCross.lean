import Published567Chords

/-! §2. Intersecting chords of a circle with four different endpoints
cross strictly, even when the hypothesis uses closed segments. -/
namespace Harborth.Arc.Disks
open Harborth.Upper
noncomputable section

variable {p q x y c : Point} {r : ℝ}

private lemma on_line (e : p ≠ q) (h : det p q x = 0) :
    ∃ t, Upper.line p q t = x := by
  unfold det at h
  by_cases f : q.1 = p.1
  · have g : q.2 - p.2 ≠ 0 := sub_ne_zero.mpr fun z => e (Prod.ext f z).symm
    refine ⟨(x.2-p.2)/(q.2-p.2),?_⟩
    ext <;> simp only [Upper.line] <;> field_simp
    · linear_combination h
    ring
  have g := sub_ne_zero.mpr f
  refine ⟨(x.1-p.1)/(q.1-p.1),?_⟩
  ext <;> simp only [Upper.line] <;> field_simp
  · ring
  linear_combination -h

lemma circle_det (a : square c p = r^2) (b : square c q = r^2)
    (u : square c x = r^2) (e : p ≠ q) (px : p ≠ x) (qx : q ≠ x) : det p q x ≠ 0 := by
  intro h
  obtain ⟨t,rfl⟩ := on_line e h
  have d : square p q ≠ 0 := by
    unfold square
    by_cases f : q.1 = p.1
    · have g : q.2 ≠ p.2 := fun g => e (Prod.ext f g).symm
      exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr g))).ne'
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr f)) (sq_nonneg _)).ne'
  have z : (1-t)*t*square p q = 0 := by
    unfold square Upper.line at *
    linear_combination (1-t)*a + t*b - u
  rcases mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_right d) with ht|ht
  · rw [← sub_eq_zero.mp ht] at qx; simp [Upper.line] at qx
  subst t; simp [Upper.line] at px

theorem cross_of_chords (a : square c p = r^2) (b : square c q = r^2)
    (u : square c x = r^2) (v : square c y = r^2) (e : p ≠ q) (d : x ≠ y)
    (px : p ≠ x) (py : p ≠ y) (qx : q ≠ x) (qy : q ≠ y)
    (hit : (_root_.segment ℝ p q ∩ _root_.segment ℝ x y).Nonempty) : Cross p q x y := by
  have hp := circle_det u v a d px.symm py.symm
  have hq := circle_det u v b d qx.symm qy.symm
  have hx := circle_det a b u e px qx
  have hy := circle_det a b v e py qy
  obtain ⟨z,l,m⟩ := hit
  obtain ⟨t,lo,hi,rfl⟩ := segment_line.mp l
  obtain ⟨s,left,right,w⟩ := segment_line.mp m
  have hs := det_self x y s
  have ht := det_self p q t
  rw [w] at hs
  rw [← w] at ht
  refine (meet_iff hp hx).mp ⟨t,s,lo.lt_of_ne ?_,hi.lt_of_ne ?_,left.lt_of_ne ?_,right.lt_of_ne ?_,w.symm⟩
  · rintro rfl;exact hp (by simpa [Upper.line] using hs)
  · rintro rfl;exact hq (by simpa [Upper.line] using hs)
  · rintro rfl;exact hx (by simpa [Upper.line] using ht)
  rintro rfl;exact hy (by simpa [Upper.line] using ht)

#print axioms cross_of_chords
end
end Harborth.Arc.Disks
