import ArcCut
import ArcTube

/-! §2, first normalization step. Arms start at their incident vertices and
stop in the edge interiors. Distinct arms may have arbitrarily many finite
intersections, including crossings between arms at the same vertex. -/
namespace Harborth.Arc.Disks
open Harborth.Upper
noncomputable section
variable {I : Type} [Fintype I] {f : I → unitInterval → Point}

structure Arms (f : I → unitInterval → Point) : Prop where
  cont : ∀ i, Continuous (f i)
  simple : ∀ i, Function.Injective (f i)
  vertex : ∀ i j t, f i t = f j 0 → t = 0
  finite : ∀ i j, i ≠ j → (Set.range (f i) ∩ Set.range (f j)).Finite

def tail (f : I → unitInterval → Point) (t : I → unitInterval) (i : I) :=
  f i '' Set.Ici (t i)

def ray (f : I → unitInterval → Point) (t : I → unitInterval) (i : I) :=
  _root_.segment ℝ (f i 0) (f i (t i))

def revised (f : I → unitInterval → Point) (t : I → unitInterval) (i : I) :=
  ray f t i ∪ tail f t i

structure Ports (f : I → unitInterval → Point) (t : I → unitInterval) (r : ℝ) : Prop where
  positive : 0 < r
  time : ∀ i, 0 < t i ∧ t i < 1
  circle : ∀ i, dist (f i (t i)) (f i 0) = r
  outside : ∀ i u, t i < u → r < dist (f i u) (f i 0)
  separate : ∀ i j, f i 0 ≠ f j 0 → ∀ u, 2*r < dist (f i u) (f j 0)
  early : ∀ i j, i ≠ j → ∀ u, 0 < u → f i u ∈ Set.range (f j) → t i < u

theorem ports (A : Arms f) (s : I → unitInterval) (ps : ∀ i, 0 < s i) :
    ∃ r t, Ports f t r ∧ ∀ i, t i < s i := by
  classical
  have bound (i : I) : ∃ b, 0 < b ∧ b ≤ s i ∧
      ∀ j, i ≠ j → ∀ u, 0 < u → f i u ∈ Set.range (f j) → b ≤ u := by
    let T (j : I) := {u : unitInterval | i ≠ j ∧ 0 < u ∧ f i u ∈ Set.range (f j)}
    have fin (j : I) : (T j).Finite := by
      by_cases e : i = j
      · simp [T,e]
      refine ((A.finite i j e).preimage (A.simple i).injOn).subset ?_
      exact fun u h => ⟨⟨u,rfl⟩,h.2.2⟩
    obtain ⟨b,hb,le⟩ := ((Set.finite_iUnion fin).insert (s i)).isCompact.exists_isLeast
      ⟨s i,Set.mem_insert _ _⟩
    refine ⟨b,?_,le (Set.mem_insert _ _),fun j ne u pos hit =>
      le (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨j,ne,pos,hit⟩))⟩
    rcases hb with e|h
    · rw [e]; exact ps i
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
    exact hj.2.1
  choose b pos bs prior using bound
  obtain ⟨v,pv,far⟩ := Arc.gap (tail f b) (fun i => {f i 0})
    (fun i => isClosed_Ici.isCompact.image (A.cont i)) (fun _ => isCompact_singleton)
    (fun _ _ => True) (by
      intro i j _
      apply Set.disjoint_left.mpr
      rintro _ ⟨u,hu,rfl⟩ e
      exact (pos i).not_ge ((A.vertex i j u e) ▸ (show b i ≤ u from hu)))
  obtain ⟨w,pw,away⟩ := Arc.gap (fun i => Set.range (f i)) (fun i => {f i 0})
    (fun i => isCompact_range (A.cont i)) (fun _ => isCompact_singleton)
    (fun i j => f i 0 ≠ f j 0) (by
      intro i j ne
      apply Set.disjoint_left.mpr
      rintro _ ⟨u,rfl⟩ e
      exact ne ((congrArg (f i) (A.vertex i j u e)).symm.trans e))
  let r := min v w
  have hr : 0 < r := lt_min pv pw
  have outside (i u) (h : b i ≤ u) : r < dist (f i u) (f i 0) := by
    have := far i i trivial _ ⟨u,h,rfl⟩ _ rfl
    exact (min_le_left v w).trans_lt (by linarith)
  choose t hit out using fun i => Arc.cut (f i) (A.cont i) hr (outside i 1 (unitInterval.le_one _))
  have before (i) : t i < b i := by
    by_contra! late
    exact (outside i _ late).ne (hit i).symm
  refine ⟨r,t,⟨hr,?_,hit,out,?_,?_⟩,fun i => (before i).trans_le (bs i)⟩
  · intro i
    refine ⟨lt_of_le_of_ne (unitInterval.nonneg _) ?_, (before i).trans_le (unitInterval.le_one _)⟩
    intro e
    have h := hit i
    rw [← e,dist_self] at h
    exact hr.ne h
  · intro i j ne u
    have := away i j ne _ ⟨u,rfl⟩ _ rfl
    unfold r; linarith [min_le_right v w]
  · exact fun i j ne u p e => (before i).trans_le (prior i j ne u p e)

#print axioms ports
end
end Harborth.Arc.Disks
