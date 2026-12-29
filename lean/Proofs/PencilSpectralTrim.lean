import RibbonCount
namespace Harborth.BasePaper.Pencil.Spectrum
open Harborth.Ribbon
noncomputable section
def interior (s : Segment) (p : Point) := s.l < p.1 ∧ p.1 < s.r ∧ s.y p.1 = p.2
def endpoint (s : Segment) (p : Point) := s.left = p ∨ s.right = p
def lead (s : Segment) (p : Point) (h : interior s p) (a : Point) : Segment :=
  if s.left = a then ⟨s.l,p.1,s.slope,s.intercept,h.1⟩
  else ⟨p.1,s.r,s.slope,s.intercept,h.2.1⟩
lemma lead_end {s : Segment} {p a : Point} (h : interior s p) (ha : endpoint s a) :
    ((lead s p h a).left = a ∧ (lead s p h a).right = p) ∨
    ((lead s p h a).right = a ∧ (lead s p h a).left = p) := by
  have he : (p.1, s.y p.1) = p := Prod.ext rfl h.2.2
  rcases ha with rfl|rfl
  · rw [lead,if_pos rfl]
    exact .inl ⟨rfl,he⟩
  · have n : s.left ≠ s.right := fun h' => s.lt.ne (congrArg Prod.fst h')
    rw [lead,if_neg n]
    exact .inr ⟨rfl,he⟩
end
end Harborth.BasePaper.Pencil.Spectrum
