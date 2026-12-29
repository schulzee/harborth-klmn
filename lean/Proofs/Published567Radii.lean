import Published567Disks

/-! The radial replacements have precisely the original pairwise
intersection sets. Every retained meeting is outside every vertex disk. -/
namespace Harborth.Arc.Disks
open Harborth.Upper
noncomputable section
variable {I : Type} {f : I → unitInterval → Point} {t : I → unitInterval} {r : ℝ}
  (p : Ports f t r) {i j : I} {z : Point}

private lemma collision {c x y : Point} (hx : dist x c = r) (hy : dist y c = r)
    (a : z ∈ _root_.segment ℝ c x) (b : z ∈ _root_.segment ℝ c y) (hr : 0 < r) :
    z = c ∨ x = y := by
  rw [segment_eq_image'] at a b
  obtain ⟨u,⟨hu,_⟩,rfl⟩ := a
  obtain ⟨v,⟨hv,_⟩,e⟩ := b
  have w := add_left_cancel e
  have h := congrArg norm w
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hu,
    abs_of_nonneg hv,← dist_eq_norm,← dist_eq_norm,hx,hy] at h
  have eq := mul_right_cancel₀ hr.ne' h
  subst v
  by_cases h0 : u = 0
  · left; simp [h0]
  right
  have a := congrArg (fun z : Point => u⁻¹ • z) w.symm
  simpa [inv_smul_smul₀ h0] using a

include p
lemma Ports.distinct (ne : i ≠ j) : f i (t i) ≠ f j (t j) :=
  fun e => (lt_irrefl _) (p.early i j ne _ (p.time i).1 ⟨_,e.symm⟩)

lemma Ports.inside (e : z ∈ ray f t i) : dist z (f i 0) ≤ r := by
  rw [ray,segment_eq_image'] at e
  obtain ⟨u,⟨hu,le⟩,rfl⟩ := e
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hu,
    ← dist_eq_norm,p.circle]
  exact mul_le_of_le_one_left p.positive.le le

lemma Ports.attach (e : z ∈ ray f t i) (h : z ∈ tail f t i) : z = f i (t i) := by
  obtain ⟨u,le,rfl⟩ := h
  rcases (show t i ≤ u from le).eq_or_lt with eq|lt
  · rw [eq]
  exact ((p.outside i u lt).not_ge (p.inside e)).elim

lemma Ports.clear (ne : i ≠ j) : Disjoint (ray f t i) (tail f t j) := by
  apply Set.disjoint_left.mpr
  rintro _ e ⟨u,hu,rfl⟩
  have a := p.inside e
  by_cases eq : f j 0 = f i 0
  · rw [← eq] at a
    rcases (show t j ≤ u from hu).eq_or_lt with h|lt
    · rw [← h] at e
      have y := p.circle j
      rw [eq] at y
      exact p.distinct ne (Arc.spoke_hits p.positive (p.circle i) e y.ge).symm
    exact (p.outside j u lt).not_ge a
  linarith [p.separate j i eq u,p.positive]

lemma Ports.touch (ne : i ≠ j) (a : z ∈ ray f t i) (b : z ∈ ray f t j) :
    z = f i 0 ∧ z = f j 0 := by
  by_cases eq : f i 0 = f j 0
  · have h := p.circle j
    rw [← eq] at h
    rw [ray,← eq] at b
    have hz := (collision (p.circle i) h a b p.positive).resolve_right (p.distinct ne)
    exact ⟨hz,hz.trans eq⟩
  have x := p.inside a
  rw [dist_comm] at x
  linarith [p.separate i j eq 0,p.inside b,dist_triangle (f i 0) z (f j 0)]

theorem Ports.preserve (ne : i ≠ j) :
    revised f t i ∩ revised f t j = Set.range (f i) ∩ Set.range (f j) := by
  have keep (i j : I) (ne : i ≠ j) (z : Point) (a : z ∈ Set.range (f i))
      (b : z ∈ Set.range (f j)) : z ∈ revised f t i := by
    obtain ⟨u,rfl⟩ := a
    rcases (show 0 ≤ u from unitInterval.nonneg u).eq_or_lt with h|lt
    · rw [← h]; exact Or.inl (left_mem_segment ..)
    exact Or.inr ⟨u,(p.early i j ne u lt b).le,rfl⟩
  ext z
  constructor
  · rintro ⟨a|⟨u,l,hu⟩,b|⟨v,k,hv⟩⟩
    · obtain ⟨x,y⟩ := p.touch ne a b
      exact ⟨⟨0,x.symm⟩,⟨0,y.symm⟩⟩
    · exact (Set.disjoint_left.mp (p.clear ne) a ⟨_,k,hv⟩).elim
    · exact (Set.disjoint_left.mp (p.clear ne.symm) b ⟨_,l,hu⟩).elim
    · exact ⟨⟨_,hu⟩,⟨_,hv⟩⟩
  · exact fun h => ⟨keep i j ne z h.1 h.2,keep j i ne.symm z h.2 h.1⟩

#print axioms Ports.preserve
end
end Harborth.Arc.Disks
