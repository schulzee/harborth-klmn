import Published567Split

/-! §2. Every sufficiently small Euclidean disk at a polygonal endpoint
cuts off just one radial segment, leaving a simple polygonal tail. -/
namespace Harborth.Arc.Disks
open Harborth.Upper
noncomputable section
variable {x y : Point} {S : Set Point}

lemma radial_sq (x y : Point) (t : ℝ) :
    square x (AffineMap.lineMap x y t) = t^2 * square x y := by
  simp [square,AffineMap.lineMap_apply_module]
  ring

theorem Polygon.spoke (P : Polygon x y S) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ →
    ∃ p T, square x p = r^2 ∧ Polygon p y T ∧ S = T ∪ segment ℝ x p ∧
      ∀ z ∈ T, z ≠ p → r^2 < square x z := by
  induction P with
  | @straight x y ne =>
    let f : ℝ →ᵃ[ℝ] Point := AffineMap.lineMap x y
    have pos := square_pos ne.symm
    refine ⟨Real.sqrt (square x y),Real.sqrt_pos.mpr pos,?_⟩
    intro r pr hr
    have h := (Real.lt_sqrt pr.le).mp hr
    obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (f := fun t : ℝ => t^2 * square x y)
      zero_le_one (by fun_prop) (show r^2 ∈ Set.Icc ((0:ℝ)^2*square x y) (1^2*square x y)
        by simpa using And.intro (sq_nonneg r) h.le)
    have mem : f t ∈ segment ℝ x y := by
      rw [segment_eq_image_lineMap]; exact ⟨t,ht,rfl⟩
    have hit : square x (f t) = r^2 := (radial_sq x y t).trans eq
    have ny : f t ≠ y := fun e => h.ne (hit.symm.trans (congrArg (square x) e))
    refine ⟨_,_,hit,.straight ny,(break_segment ne mem).1.trans (Set.union_comm _ _),?_⟩
    have tail : segment ℝ (f t) y = f '' Set.Icc t 1 := by
      rw [← segment_eq_Icc ht.2,image_segment]
      simp [f]
    rw [tail]
    rintro _ ⟨u,hu,rfl⟩ diff
    have lt : t < u := lt_of_le_of_ne hu.1 (fun e => diff (congrArg f e.symm))
    rw [← eq,show square x (f u) = _ from radial_sq x y u]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ lt ht.1 (by decide)) pos
  | @join x m y A B a b only ia _ =>
    have compact : IsCompact B := by
      obtain ⟨γ,_,rfl⟩ := b.path
      exact isCompact_range γ.continuous
    obtain ⟨w,hw,mn⟩ := compact.exists_isMinOn ⟨m,b.ends.1⟩
      (show Continuous (square x) by unfold square; fun_prop).continuousOn
    have nx : w ≠ x := by rintro rfl; exact a.ne (only _ a.ends.1 hw)
    have pos := square_pos nx
    obtain ⟨ρ,pρ,step⟩ := ia
    refine ⟨min ρ (Real.sqrt (square x w)),lt_min pρ (Real.sqrt_pos.mpr pos),?_⟩
    intro r pr hr
    obtain ⟨p,T,hp,poly,eq,far⟩ := step r pr (lt_min_iff.mp hr).1
    subst A
    refine ⟨p,T ∪ B,hp,poly.join b (fun z h => only z (.inl h)),?_,?_⟩
    · rw [Set.union_right_comm]
    · rintro z (hz|hz) ne
      · exact far z hz ne
      exact ((Real.lt_sqrt pr.le).mp (lt_min_iff.mp hr).2).trans_le (mn hz)

#print axioms Polygon.spoke
end
end Harborth.Arc.Disks
