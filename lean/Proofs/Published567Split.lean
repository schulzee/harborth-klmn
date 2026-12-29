import Published567Glue
import Published567Contacts

/-! §2. Split a simple polygon at an arbitrary interior point. -/
namespace Harborth.Arc.Disks
open Harborth.Upper
noncomputable section
variable {x y c : Point} {S : Set Point}

lemma break_segment (ne : x ≠ y) (hc : c ∈ segment ℝ x y) :
    segment ℝ x y = segment ℝ x c ∪ segment ℝ c y ∧
    ∀ z ∈ segment ℝ x c, z ∈ segment ℝ c y → z = c := by
  let f : ℝ →ᵃ[ℝ] Point := AffineMap.lineMap x y
  have inj : Function.Injective f := AffineMap.lineMap_injective ℝ ne
  have all : segment ℝ x y = f '' Set.Icc 0 1 := segment_eq_image_lineMap ℝ _ _
  rw [all] at hc
  obtain ⟨t,ht,rfl⟩ := hc
  have left : segment ℝ x (f t) = f '' Set.Icc 0 t := by
    rw [← segment_eq_Icc ht.1,image_segment]
    simp [f]
  have right : segment ℝ (f t) y = f '' Set.Icc t 1 := by
    rw [← segment_eq_Icc ht.2,image_segment]
    simp [f]
  rw [all,left,right,← Set.image_union,Set.Icc_union_Icc_eq_Icc ht.1 ht.2]
  refine ⟨rfl,?_⟩
  rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
  exact congrArg f (le_antisymm hu.2 (hv.1.trans_eq (inj eq)))

namespace Polygon

lemma ne (P : Polygon x y S) : x ≠ y := by
  obtain ⟨γ,inj,_⟩ := P.path
  exact fun h => zero_ne_one (inj (γ.source.trans (h.trans γ.target.symm)))

theorem split_at (P : Polygon x y S) (hc : c ∈ S) (xc : x ≠ c) (cy : c ≠ y) :
    ∃ L R, Polygon x c L ∧ Polygon c y R ∧ S = L ∪ R ∧
      ∀ z ∈ L, z ∈ R → z = c := by
  induction P with
  | straight ne =>
    exact ⟨_,_,.straight xc,.straight cy,break_segment ne hc⟩
  | @join x m y A B a b only ia ib =>
    by_cases eq : c = m
    · subst c; exact ⟨A,B,a,b,rfl,only⟩
    rcases hc with ha|hb
    · obtain ⟨L,R,l,r,rfl,k⟩ := ia ha xc eq
      have far (z) (h : z ∈ R) (v : z ∈ B) := only z (.inr h) v
      refine ⟨L,R ∪ B,l,r.join b far,Set.union_assoc _ _ _,?_⟩
      rintro z hz (v|v)
      · exact k z hz v
      have zm := only z (.inl hz) v
      exact k z hz (zm.symm ▸ r.ends.2)
    · obtain ⟨L,R,l,r,rfl,k⟩ := ib hb (Ne.symm eq) cy
      have far (z) (h : z ∈ A) (v : z ∈ L) := only z h (.inl v)
      refine ⟨A ∪ L,R,a.join l far,r,(Set.union_assoc _ _ _).symm,?_⟩
      rintro z (hz|hz) v
      · have zm := only z hz (.inr v)
        exact k z (zm.symm ▸ l.ends.1) v
      exact k z hz v

#print axioms split_at
end Polygon
end
end Harborth.Arc.Disks
