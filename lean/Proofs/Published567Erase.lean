import Published567Polygon

/-! §2. Erase loops after concatenating polygonal pieces. No restriction is
placed on the intersections, and every retained point is in the input union. -/
namespace Harborth.Arc.Disks.Polygon
open Harborth.Upper
variable {x y z w : Point} {S T U : Set Point}

theorem erase_join (a : Polygon x y S) (b : Polygon y z T) (ne : x ≠ z) :
    ∃ R ⊆ S ∪ T, Polygon x z R := by
  induction b generalizing S with
  | straight => exact a.extend ne
  | @join y v z L M l m _ ih jh =>
    by_cases e : x = v
    · subst v
      exact ⟨M,Set.subset_union_right.trans Set.subset_union_right,m⟩
    obtain ⟨P,sub,p⟩ := ih a e
    obtain ⟨R,inc,r⟩ := jh p ne
    rw [← Set.union_assoc]
    exact ⟨R,inc.trans (Set.union_subset_union sub (Set.Subset.refl _)),r⟩

theorem erase_three (a : Polygon x y S) (b : Polygon y z T) (c : Polygon z w U) (ne : x ≠ w) :
    ∃ R ⊆ (S ∪ T) ∪ U, Polygon x w R := by
  by_cases e : x = z
  · subst z;exact ⟨U,Set.subset_union_right,c⟩
  obtain ⟨P,sub,p⟩ := a.erase_join b e
  obtain ⟨R,inc,r⟩ := p.erase_join c ne
  exact ⟨R,inc.trans (Set.union_subset_union sub (Set.Subset.refl _)),r⟩

#print axioms erase_join
#print axioms erase_three
end Harborth.Arc.Disks.Polygon
