import PencilSpectralContact
import PencilSpectralPieces
namespace Harborth.BasePaper.Pencil.Spectrum
open Harborth.Upper Harborth.Ribbon
open scoped Classical
noncomputable section
variable {a b c : ℕ} {s t : Segment} {p q r : Ribbon.Point} {ss tt : List Segment}

def side (s : Segment) (x y : Ribbon.Point) :=
  (s.left = x ∧ s.right = y) ∨ (s.right = x ∧ s.left = y)

lemma walk_join {a b c} {l m : List Segment} (h : Walk a b l) (g : Walk b c m) :
    Walk a c (l++m) := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h (ih g)

lemma walk_split {a b} (h : Walk a b (ss ++ s::tt)) :
    ∃ x y, Walk a x ss ∧ side s x y ∧ Walk y b tt := by
  induction ss generalizing a with
  | nil =>
    cases h with
    | cons h t => exact ⟨_,_,.nil _,h,t⟩
  | cons r l ih =>
    cases h with
    | cons h t =>
      obtain ⟨x,y,u,v,w⟩ := ih t
      exact ⟨x,y,.cons h u,v,w⟩

lemma walk_nil {a b} (h : Walk a b []) : a = b := by cases h; rfl

lemma side_left (h : side s p q) : endpoint s p := h.imp And.left And.left

lemma joint_ends {b} (h : Segment.Joint t s b) (h1 : side s p q)
    (h2 : endpoint t q) : ¬endpoint t p := by
  have hn : s.left ≠ s.right := fun h' => s.lt.ne (congrArg Prod.fst h')
  have sl := s.lt
  have tl := t.lt
  intro h3
  have h4 : (t.l = s.l ∧ t.r = s.r) ∨ (t.l = s.r ∧ t.r = s.l) := by
    rcases h1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold endpoint at * <;>
      simp only [Segment.left,Segment.right,Prod.mk.injEq] at * <;> grind
  cases h with
  | right _ ne _ => grind
  | left _ ne _ => grind
  | first he => have h' : t.l = s.r := congrArg Prod.fst he; grind
  | second he => have h' : t.r = s.l := congrArg Prod.fst he; grind

lemma independent {D : Drawing a b c} {e d : E a b c}
    (h : Upper.Separate e d) (no : ¬ Meet D e d) : Apart (D.pathOf e) (D.pathOf d) := by
  intro u hu w hw
  refine ⟨D.regular _ _ _ _ (edge_color e) (edge_color d) h.1 h.2.1 h.2.2.1 h.2.2.2 _ hu _ hw,?_⟩
  intro hc
  apply no
  refine ⟨h,?_⟩
  have t : ∀ {I : Type} (l : List I) (f : I → ℕ) (i : I), i ∈ l → f i ≤ (l.map f).sum := by
    intro I l f i hi
    induction l with
    | nil => contradiction
    | cons j l ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp hi with rfl|h
      · omega
      have := ih h
      omega
  apply lt_of_lt_of_le _ (t _ _ u hu)
  apply lt_of_lt_of_le _ (t _ _ w hw)
  simp [(Segment.cross_iff_proper _ _).mp hc]

lemma all_touch {D : Drawing a b c} {e d : E a b c} {v : Vertex a b c}
    (he : incident v e) (hd : incident v d) (ne : e ≠ d)
    (ht : t ∈ D.pathOf e) (hs : s ∈ D.pathOf d) : Touch t s (D.pos v) := by
  obtain ⟨u,l,u0,_,apart,h⟩ := head_star D he hd ne
  have h' : s ∈ u::l := by
    rw [← u0]
    rcases hd with rfl|rfl
    · simpa [other,TripArc.Stars.pathOf] using hs
    · have neq : (ends d).2 ≠ (ends d).1 := fun eq => edge_color d (congrArg color eq.symm)
      simpa [other,neq,D.rev _ _ (edge_color d),TripArc.Stars.pathOf] using hs
  rcases List.mem_cons.mp h' with rfl|hs
  · exact h t ht
  exact .inl (apart _ ht _ hs)

lemma touches {D : Drawing a b c} {e d : E a b c}
    (he : e ≠ d) (hn : ¬ Meet D e d)
    (ht : t ∈ D.pathOf e) (hs : s ∈ D.pathOf d) (hp : interior s p) : ¬ interior t p := by
  by_cases h : Upper.Separate e d
  · exact clear_no_meet hp (independent h hn _ ht _ hs)
  obtain ⟨u,v⟩ := shares h
  rcases all_touch (D:=D) u v he ht hs with h|⟨_,_,h⟩
  · exact clear_no_meet hp h
  · exact joint_no_meet hp h

#print axioms touches
end
end Harborth.BasePaper.Pencil.Spectrum
