import Published567Bands
import Published567Subsegment

/-! §2. All bands in a drawing admit simultaneous simple polygonal
replacements, preserving their endpoints. Every intersection is on
both of the original bands. No replacement introduces a vertex. -/
namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks
noncomputable section
variable {l m n : ℕ} {D : Ordinary l m n} {U : D.Sites} (M : D.Windows U)

lemma middle_safe (p : D.Band) : middle M p ⊆ (D.markSet ∪ Set.range D.pos)ᶜ := by
  intro z hz
  rintro (h|⟨v,rfl⟩)
  · exact middle_free M p hz h
  have free := middle_free M p hz
  have hit : D.pos v ∈ Set.range (D.arc p.1) :=
    Set.image_subset_range _ _ (middle_span M p hz)
  apply D.noVertex p.1 v _ _ hit
  · rintro rfl
    exact free ⟨⟨p.1,⟨0,.inl rfl⟩⟩,D.start _⟩
  · rintro rfl
    exact free ⟨⟨p.1,⟨1,.inr (.inl rfl)⟩⟩,D.finish _⟩

lemma protected_exits
    (lines : ∀ e i, ∃ a b : Point, ∀ x ∈ U e i, x ∈ Set.range (D.arc e) → x ∈ segment ℝ a b)
    (p : D.Band) :
    Disjoint (segment ℝ (D.first p) (entry M p)) (segment ℝ (D.last p) (exit M p)) ∧
    exits (D.first p) (D.last p) (entry M p) (exit M p) ⊆ D.span p := by
  obtain ⟨a,b,A⟩ := lines p.1 p.2.val.1
  obtain ⟨c,d,B⟩ := lines p.1 p.2.val.2
  have L : segment ℝ (D.first p) (entry M p) ⊆
      D.arc p.1 '' Set.Icc p.2.val.1.val ((M p.1).b p.2.val.1) := by
    apply subsegment (D.cont _) ((M p.1).contains _).2 (p := a) (q := b)
    rintro _ ⟨t,ht,rfl⟩
    exact A _ ((M p.1).localize _ ⟨t,⟨((M p.1).contains _).1.trans ht.1,ht.2⟩,rfl⟩) ⟨t,rfl⟩
  have R : segment ℝ (D.last p) (exit M p) ⊆
      D.arc p.1 '' Set.Icc ((M p.1).a p.2.val.2) p.2.val.2.val := by
    rw [segment_symm]
    apply subsegment (D.cont _) ((M p.1).contains _).1 (p := c) (q := d)
    rintro _ ⟨t,ht,rfl⟩
    exact B _ ((M p.1).localize _ ⟨t,⟨ht.1,ht.2.trans ((M p.1).contains _).2⟩,rfl⟩) ⟨t,rfl⟩
  have gap := (M p.1).gap _ _ p.2.property.1
  constructor
  · apply Disjoint.mono L R
    apply Set.disjoint_left.mpr
    rintro _ ⟨t,ht,rfl⟩ ⟨u,hu,eq⟩
    exact (ht.2.trans_lt (gap.trans_le hu.1)).ne (D.simple _ eq).symm
  · exact Set.union_subset
      (L.trans (Set.image_mono (Set.Icc_subset_Icc le_rfl
        (gap.le.trans ((M p.1).contains _).1))))
      (R.trans (Set.image_mono (Set.Icc_subset_Icc
        (((M p.1).contains _).2.trans gap.le) le_rfl)))

theorem polygons
    (localLines : ∀ e (i : D.Label e), ∃ V : Set Point, IsOpen V ∧ D.arc e i.val ∈ V ∧
      ∃ a b : Point, ∀ x ∈ V, x ∈ Set.range (D.arc e) → x ∈ segment ℝ a b) :
    ∃ F : D.Band → Set Point,
      (∀ p, Polygon (D.first p) (D.last p) (F p) ∧
        F p ⊆ D.span p ∪ (D.markSet ∪ Set.range D.pos)ᶜ) ∧
      ∀ p q, p ≠ q → F p ∩ F q ⊆ D.span p ∩ D.span q := by
  classical
  choose U op loc lines using localLines
  obtain ⟨M⟩ := windows (D := D) (U := U) op loc
  have arcs (p : D.Band) : ∃ γ : _root_.Path (entry M p) (exit M p), Set.range γ = middle M p := by
    obtain ⟨γ,_,im⟩ := (M p.1).arc (D.cont _) (D.simple _) p.2
    exact ⟨γ,im⟩
  choose γ im using arcs
  have old := protected_exits M lines
  have op' : IsOpen (D.markSet ∪ Set.range D.pos)ᶜ :=
    ((Set.finite_range _).isClosed.union (Set.finite_range _).isClosed).isOpen_compl
  obtain ⟨F,poly,inter⟩ := bridge_family D.first D.last (entry M) (exit M) γ
    (fun _ => (D.markSet ∪ Set.range D.pos)ᶜ) (fun _ => op')
    (fun p => by rw [im]; exact middle_safe M p)
    (fun p h => h (.inl ⟨⟨p.1,p.2.val.1⟩,rfl⟩)) (fun p h => h (.inl ⟨⟨p.1,p.2.val.2⟩,rfl⟩))
    (fun p => (old p).1)
    (fun p q ne => by simpa only [im] using (show Disjoint (middle M p) (middle M q) from middle_disjoint M ne))
    (fun p q ne => by rw [im]; exact (middle_clear M p q ne).mono_right (old q).2)
  exact ⟨F,fun p => ⟨(poly p).1,(poly p).2.trans
      (Set.union_subset_union (old p).2 (Set.Subset.refl _))⟩,
    fun p q ne => (inter p q ne).trans (Set.inter_subset_inter (old p).2 (old q).2)⟩

#print axioms protected_exits
#print axioms polygons
end
end Harborth.TripArc.Ordinary
