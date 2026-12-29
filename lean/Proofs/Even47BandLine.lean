import Even47CopyPolygon
import ArcTube

/-! A thin family of parallel strands along a segment. End offsets may
differ. The signed side at either end controls joins at polygon bends. -/
namespace Harborth.Even47.Band
open Harborth.Upper Harborth.Arc.Disks Filter Topology
noncomputable section

abbrev Seg (x y : Point) := _root_.segment ℝ x y
def shift (x u : Point) (t : ℝ) := x + t • u
def side (x u z : Point) := det x (x+u) z
def left (x y u : Point) := side x u y < 0

@[simp] theorem shift_zero (x u : Point) : shift x u 0 = x := by simp [shift]
@[simp] theorem side_shift (x u : Point) (t : ℝ) : side x u (shift x u t) = 0 := by
  simp [side,shift,det]; ring

lemma left_ne {x y u : Point} (h : left x y u) : u ≠ 0 := by
  rintro rfl
  simp [left,side,det] at h

lemma shift_inj {x u : Point} (hu : u ≠ 0) : Function.Injective (shift x u) := by
  intro s t e
  exact smul_left_injective ℝ hu (add_left_cancel e)

structure Bundle (x y : Point) (S : Set Point) (u v : Point) (F : ℝ → Set Point) : Prop where
  zero : F 0 = S
  poly : ∀ᶠ t in 𝓝 0, Polygon (shift x u t) (shift y v t) (F t)
  small : ∀ O : Set Point, IsOpen O → S ⊆ O → ∀ᶠ t in 𝓝 0, F t ⊆ O
  start : ∃ U ∈ 𝓝 x, ∀ᶠ t in 𝓝 0, ∀ p ∈ F t, p ∈ U → p = shift x u t ∨ side x u p < 0
  finish : ∃ U ∈ 𝓝 y, ∀ᶠ t in 𝓝 0, ∀ p ∈ F t, p ∈ U → p = shift y v t ∨ 0 < side y v p
  separate : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), p.1 < p.2 → Disjoint (F p.1) (F p.2)

variable {x y u v : Point}

lemma left_finish (h : left x y v) : 0 < side y v x := by
  simp [left,side,det] at *
  linarith

lemma start_near (h : left x y u) (v : Point) :
    ∀ᶠ t in 𝓝 (0:ℝ), side x u (shift y v t) < 0 := by
  have c : Continuous (fun t => side x u (shift y v t)) := by unfold side det shift; fun_prop
  exact (isOpen_lt c continuous_const).eventually_mem (by simpa [left] using h : side x u (shift y v 0) < 0)

lemma finish_near (h : left x y v) (u : Point) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < side y v (shift x u t) := by
  have c : Continuous (fun t => side y v (shift x u t)) := by unfold side det shift; fun_prop
  exact (isOpen_lt continuous_const c).eventually_mem
    (by simpa using left_finish h : 0 < side y v (shift x u 0))

lemma line_disjoint (x y u v : Point) {s t : ℝ} (st : s < t)
    (h : side x u (shift y v s) < 0) (k : 0 < side y v (shift x u s)) :
    Disjoint (Seg (shift x u s) (shift y v s)) (Seg (shift x u t) (shift y v t)) := by
  have a : 0 < det (shift x u s) (shift y v s) (shift x u t) := by
    have eq : det (shift x u s) (shift y v s) (shift x u t) =
        (t-s)*(-side x u (shift y v s)) := by simp [side,det,shift]; ring
    rw [eq]; exact mul_pos (sub_pos.mpr st) (neg_pos.mpr h)
  have b : 0 < det (shift x u s) (shift y v s) (shift y v t) := by
    have eq : det (shift x u s) (shift y v s) (shift y v t) =
        (t-s)*side y v (shift x u s) := by simp [side,det,shift]; ring
    rw [eq]; exact mul_pos (sub_pos.mpr st) k
  apply Set.disjoint_left.mpr
  intro p r q
  obtain ⟨i,_,_,rfl⟩ := segment_line.mp r
  obtain ⟨j,hj,j1,e⟩ := segment_line.mp q
  have z := det_self (shift x u s) (shift y v s) i
  rw [← e,det_line] at z
  rcases hj.eq_or_lt with eq|pos
  · subst j; simp at z; exact a.ne' z
  exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr j1) a.le) (mul_pos pos b)).ne' z

theorem segment_bundle (a : left x y u) (b : left x y v) :
    Bundle x y (Seg x y) u v (fun t => Seg (shift x u t) (shift y v t)) where
  zero := by simp
  poly := by
    filter_upwards [start_near a v] with t h
    apply Polygon.straight
    intro e
    rw [← e,side_shift] at h
    exact lt_irrefl _ h
  small := by
    intro O op sub
    have c : IsCompact (Seg x y) := by
      unfold Seg; rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
    obtain ⟨δ,hδ,inside⟩ := c.exists_thickening_subset_open op sub
    have near (p w : Point) : ∀ᶠ t in 𝓝 0, dist (shift p w t) p < δ := by
      have c : Continuous (shift p w) := by unfold shift; fun_prop
      exact c.continuousAt.eventually (Metric.ball_mem_nhds _ hδ) |>.mono fun t ht =>
        by simpa [Metric.mem_ball] using ht
    filter_upwards [near x u,near y v] with t h k z hz
    obtain ⟨w,hw,d⟩ := Harborth.Arc.nearSegment h k hz
    exact inside (Metric.mem_thickening_iff.mpr ⟨w,hw,d⟩)
  start := by
    refine ⟨Set.univ,univ_mem,?_⟩
    filter_upwards [start_near a v] with t h p hp _
    obtain ⟨i,hi,_,rfl⟩ := segment_line.mp hp
    rcases hi.eq_or_lt with eq|pos
    · subst i; left; simp [Upper.line]
    right
    rw [side,det_line,← side,side_shift]
    simpa [side] using mul_neg_of_pos_of_neg pos h
  finish := by
    refine ⟨Set.univ,univ_mem,?_⟩
    filter_upwards [finish_near b u] with t h p hp _
    obtain ⟨i,_,hi,rfl⟩ := segment_line.mp hp
    rcases hi.eq_or_lt with eq|lt
    · subst i; left; simp [Upper.line]
    right
    rw [side,det_line,show det y (y+v) (shift y v t) = 0 from side_shift ..]
    simpa [side] using mul_pos (sub_pos.mpr lt) h
  separate := by
    have c : Tendsto Prod.fst (𝓝 ((0:ℝ),(0:ℝ))) (𝓝 0) := continuous_fst.continuousAt
    filter_upwards [c.eventually (start_near a v),c.eventually (finish_near b u)] with p h k lt
    exact line_disjoint _ _ _ _ lt h k

#print axioms segment_bundle
end
end Harborth.Even47.Band
