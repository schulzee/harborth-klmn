import Published567Corridors

/-! §2. Separate the marked sites of one edge in its parameter domain.
Use real margins on each side, shortened near the two endpoints. -/
namespace Harborth.Arc.Disks
open Harborth.Upper Metric
noncomputable section
variable {I : Type} {g : unitInterval → Point} {t : I → unitInterval} {U : I → Set Point}

structure Marks (g : unitInterval → Point) (t : I → unitInterval) (U : I → Set Point) where
  a : I → unitInterval
  b : I → unitInterval
  start : ∀ i, t i = 0 → a i = 0
  finish : ∀ i, t i = 1 → b i = 1
  left : ∀ i, 0 < t i → 0 < a i ∧ a i < t i
  right : ∀ i, t i < 1 → t i < b i ∧ b i < 1
  contains : ∀ i, t i ∈ Set.Icc (a i) (b i)
  length : ∀ i, a i < b i
  gap : ∀ i j, t i < t j → b i < a j
  localize : ∀ i, g '' Set.Icc (a i) (b i) ⊆ U i
  separate : Pairwise fun i j =>
    Disjoint (g '' Set.Icc (a i) (b i)) (g '' Set.Icc (a j) (b j))

private lemma around (s : unitInterval) {δ : ℝ} (pos : 0 < δ) :
    ∃ a b : unitInterval, (s = 0 → a = 0) ∧ (s = 1 → b = 1) ∧
    (0 < s → 0 < a ∧ a < s) ∧ (s < 1 → s < b ∧ b < 1) ∧
    s ∈ Set.Icc a b ∧ a < b ∧ Set.Icc a b ⊆ closedBall s δ := by
  have lo := s.property.1
  have hi := s.property.2
  let a : unitInterval := ⟨max (s.val-δ) (s.val/2),
    le_max_of_le_right (by linarith),max_le (by linarith) (by linarith)⟩
  let b : unitInterval := ⟨min (s.val+δ) ((1+s.val)/2),
    le_min (by linarith) (by linarith),min_le_of_right_le (by linarith)⟩
  have sa : a.val ≤ s.val := max_le (by linarith) (by linarith)
  have sb : s.val ≤ b.val := le_min (by linarith) (by linarith)
  have L (h : 0 < s.val) : 0 < a.val ∧ a.val < s.val :=
    ⟨lt_max_of_lt_right (by linarith),max_lt (by linarith) (by linarith)⟩
  have R (h : s.val < 1) : s.val < b.val ∧ b.val < 1 :=
    ⟨lt_min (by linarith) (by linarith),min_lt_of_right_lt (by linarith)⟩
  refine ⟨a,b,fun h => le_antisymm ((show a ≤ s from sa).trans_eq h) (unitInterval.nonneg _),
    fun h => le_antisymm (unitInterval.le_one _) (h ▸ (show s ≤ b from sb)),
    fun h => L h,fun h => R h,⟨sa,sb⟩,?_,?_⟩
  · by_cases h : 0 < s.val
    · exact (L h).2.trans_le sb
    exact sa.trans_lt (R (by linarith)).1
  · intro u hu
    rw [mem_closedBall,Subtype.dist_eq,Real.dist_eq,abs_le]
    have l : s.val - δ ≤ u.val := (le_max_left _ _).trans (show a.val ≤ u.val from hu.1)
    have r : u.val ≤ s.val + δ := (show u.val ≤ b.val from hu.2).trans (min_le_left _ _)
    constructor <;> linarith

theorem marks [Finite I] (cont : Continuous g) (inj : Function.Injective g)
    (distinct : Function.Injective t) (op : ∀ i, IsOpen (U i)) (inside : ∀ i, g (t i) ∈ U i) :
    Nonempty (Marks g t U) := by
  let S := fun i => ({t i} : Set unitInterval)
  have diff : Pairwise fun i j => Disjoint (S i) (S j) :=
    fun i j ne => Set.disjoint_singleton.mpr (distinct.ne ne)
  obtain ⟨δ,pos,sub,dis⟩ := uniform_corridors (S := S) (U := fun i => g ⁻¹' U i)
    (K := fun _ => ∅) (fun _ => isCompact_singleton) diff (fun i => (op i).preimage cont)
    (fun i => Set.singleton_subset_iff.mpr (inside i)) (fun _ => isClosed_empty)
    (fun _ => by simp)
  choose a b zero one l r mem len ball using fun i => around (t i) pos
  have small (i) : Set.Icc (a i) (b i) ⊆ cthickening δ (S i) :=
    (ball i).trans (closedBall_subset_cthickening (Set.mem_singleton _) _)
  have apart (i j) (ne : i ≠ j) : Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j)) :=
    (dis ne).mono (small i) (small j)
  refine ⟨⟨a,b,zero,one,l,r,mem,len,?_,?_,?_⟩⟩
  · intro i j lt
    by_contra! ov
    exact Set.disjoint_left.mp (apart i j (fun h => lt.ne (congrArg t h)))
      (show max (a i) (a j) ∈ Set.Icc (a i) (b i) from
        ⟨le_max_left _ _,max_le (len i).le ov⟩)
      ⟨le_max_right _ _,max_le ((mem i).1.trans (lt.le.trans (mem j).2)) (len j).le⟩
  · rintro i _ ⟨u,h,rfl⟩
    exact (sub i).1 (small i h)
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,h,rfl⟩ ⟨v,k,eq⟩
    exact Set.disjoint_left.mp (apart i j ne) h (inj eq ▸ k)

#print axioms marks
end
end Harborth.Arc.Disks
