import Even47BandIncidence

/-! Simultaneous realization outside endpoint windows for arbitrary
finite multiplicities. Parameters along one old edge need be distinct
only eventually. -/
namespace Harborth.Even47.Band
open Harborth.Upper Harborth.TripArc Harborth.TripArc.Ordinary Harborth.Arc.Disks Filter Topology
noncomputable section
variable {l m n : ℕ} {D : Ordinary l m n} {U : D.Sites} {M : D.Windows U}
  {e f g : Edge l m n}

theorem avoid_three (A : Lanes M e) (B : Lanes M f) (C : Lanes M g)
    (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g) :
    ∃ O : Set Point, (∀ᶠ r : ℝ × ℝ in 𝓝 (0,0), A.family r.1 ∩ B.family r.2 ⊆ O) ∧
      ∀ᶠ s in 𝓝 0, Disjoint O (C.family s) := by
  have sub : body M e ∩ body M f ⊆ (body M g)ᶜ := by
    intro z hz hg
    have k := body_meets M hz
    exact D.noTriple e f g ef fg eg z k.2 k.1.1 k.1.2 (Set.image_subset_range _ _ hg)
  obtain ⟨O,op,sub',cl⟩ := normal_exists_closure_subset
    ((closed_polygon A.bundle.original).inter (closed_polygon B.bundle.original))
    (closed_polygon C.bundle.original).isOpen_compl sub
  refine ⟨O,nearby A.bundle B.bundle op sub',?_⟩
  filter_upwards [C.bundle.small _ isClosed_closure.isOpen_compl
    (fun _ h k => cl k h)] with s hs
  exact Set.disjoint_left.mpr fun _ h k => hs k (subset_closure h)

variable {I : Type} {R : Type*} {L : Filter R}
  {π : I → Edge l m n} {r : R → I → ℝ}

def Intersections (D : Ordinary l m n) (e f : Edge l m n) (S T : Set Point) : Prop :=
  (e = f ∨ D.meetings e f = ∅) ∧ Disjoint S T ∨
  (e ≠ f ∧ (D.meetings e f).Nonempty) ∧ ∃ y, S ∩ T = {y} ∧ TransverseAt S T y

theorem Intersections.disjoint {S T : Set Point} (h : Intersections D e f S T)
    (eq : e = f) : Disjoint S T := by
  rcases h with a|a
  · exact a.2
  exact (a.1.1 eq).elim

theorem realizes_pair (red : D.Reduced) (ch : Chords M) (A : ∀ e, Lanes M e)
    (tend : ∀ i, Tendsto (fun a => r a i) L (𝓝 0))
    (distinct : ∀ᶠ a in L, ∀ i j, i ≠ j → π i = π j → r a i ≠ r a j)
    {i j : I} (ne : i ≠ j) :
    ∀ᶠ a in L, Intersections D (π i) (π j) ((A (π i)).family (r a i))
      ((A (π j)).family (r a j)) := by
  have pair := (tend i).prodMk_nhds (tend j)
  by_cases eq : π i = π j
  · filter_upwards [distinct,pair.eventually (A (π j)).bundle.separate,
      ((tend j).prodMk_nhds (tend i)).eventually (A (π j)).bundle.separate] with a h p q
    refine .inl ⟨.inl eq,?_⟩
    rw [eq]
    rcases lt_or_gt_of_ne (h i j ne eq) with lt|lt
    · exact p lt
    exact (q lt).symm
  rcases Set.eq_empty_or_nonempty (D.meetings (π i) (π j)) with h|⟨p,h⟩
  · filter_upwards [pair.eventually (no_cross_lanes (A _) (A _) h)] with a d
    exact .inl ⟨.inr h,d⟩
  filter_upwards [pair.eventually (cross_lanes ch red (A _) (A _) eq h)] with a k
  exact .inr ⟨⟨eq,p,h⟩,k⟩

structure System (M : D.Windows U) (A : ∀ e, Lanes M e)
    (π : I → Edge l m n) (s : I → ℝ) : Prop where
  paths : ∀ i, Polygon (shift (D.arc (π i) (start M (π i))) (A (π i)).first (s i))
    (shift (D.arc (π i) (stop M (π i))) (A (π i)).last (s i)) ((A (π i)).family (s i))
  clear : ∀ i, (A (π i)).family (s i) ⊆ (Set.range D.pos)ᶜ
  hits : ∀ i j, i ≠ j → Intersections D (π i) (π j)
    ((A (π i)).family (s i)) ((A (π j)).family (s j))
  simple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    Disjoint ((A (π i)).family (s i) ∩ (A (π j)).family (s j)) ((A (π k)).family (s k))

theorem realizes [Finite I] (red : D.Reduced) (ch : Chords M) (A : ∀ e, Lanes M e)
    (tend : ∀ i, Tendsto (fun a => r a i) L (𝓝 0))
    (distinct : ∀ᶠ a in L, ∀ i j, i ≠ j → π i = π j → r a i ≠ r a j) :
    ∀ᶠ a in L, System M A π (r a) := by
  have pair (i j : I) : ∀ᶠ a in L, i ≠ j → Intersections D (π i) (π j)
      ((A (π i)).family (r a i)) ((A (π j)).family (r a j)) := by
    by_cases ne : i = j
    · exact Eventually.of_forall fun _ h => (h ne).elim
    exact (realizes_pair red ch A tend distinct ne).mono fun _ h _ => h
  have triple (i j k : I) : ∀ᶠ a in L, i ≠ j → i ≠ k → j ≠ k →
      Disjoint ((A (π i)).family (r a i) ∩ (A (π j)).family (r a j)) ((A (π k)).family (r a k)) := by
    by_cases e : π i = π j
    · filter_upwards [pair i j] with a p ij _ _
      exact Set.disjoint_left.mpr fun _ m _ => Set.disjoint_left.mp ((p ij).disjoint e) m.1 m.2
    by_cases f : π i = π k
    · filter_upwards [pair i k] with a p _ ik _
      exact ((p ik).disjoint f).mono_left Set.inter_subset_left
    by_cases g : π j = π k
    · filter_upwards [pair j k] with a p _ _ jk
      exact ((p jk).disjoint g).mono_left Set.inter_subset_right
    obtain ⟨O,h,w⟩ := avoid_three (A _) (A _) (A _) e f g
    filter_upwards [((tend i).prodMk_nhds (tend j)).eventually h,(tend k).eventually w] with a m n _ _ _
    exact n.mono_left m
  filter_upwards [eventually_all.mpr (fun i => (tend i).eventually (A (π i)).bundle.poly),
    eventually_all.mpr (fun i => (tend i).eventually ((A (π i)).bundle.small _
      (Set.finite_range D.pos).isClosed.isOpen_compl (fun _ h => body_safe M h))),
    eventually_all.mpr (fun i => eventually_all.mpr (pair i)),
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => eventually_all.mpr (triple i j)))]
    with a p c h t
  exact ⟨p,c,h,t⟩

#print axioms realizes
end
end Harborth.Even47.Band
