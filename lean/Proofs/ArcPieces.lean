import RibbonStraight

/-! Closed segment traces and the polygonal walk associated to a finite
    sample sequence, in the same real plane as the continuous arcs. -/
namespace Harborth.Arc
open Harborth.Ribbon Harborth.Ribbon.Straight
noncomputable section

def trace (s : Segment) : Set Point := _root_.segment ℝ s.left s.right

theorem trace_seg (p q : Point) (h : p.1 ≠ q.1) :
    trace (seg p q) = _root_.segment ℝ p q := by
  unfold trace
  rcases endpoints h with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  · rw [a,b,segment_symm]

theorem mem_trace {s : Segment} {x : ℝ} (h : s.l ≤ x ∧ x ≤ s.r) :
    (x,s.y x) ∈ trace s := by
  have hd := sub_pos.mpr s.lt
  refine ⟨(s.r-x)/(s.r-s.l), (x-s.l)/(s.r-s.l),
    div_nonneg (sub_nonneg.mpr h.2) hd.le, div_nonneg (sub_nonneg.mpr h.1) hd.le, ?_, ?_⟩
  · rw [← add_div,div_eq_one_iff_eq hd.ne']; ring
  · apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,Segment.left,Segment.right,Segment.y] <;> field_simp <;> ring

theorem clear {s t : Segment} (h : Segment.Separate s t) (d : Disjoint (trace s) (trace t)) :
    Segment.Clear s t := by
  refine ⟨h,?_⟩
  intro cr
  obtain ⟨x,⟨a,b⟩,⟨c,e⟩,eq,_⟩ := (Segment.cross_iff_proper s t).mp cr
  exact Set.disjoint_left.mp d (mem_trace ⟨a.le,b.le⟩) (by rw [eq]; exact mem_trace ⟨c.le,e.le⟩)

def chain {N : ℕ} (p : Fin (N+1) → Point) :=
  List.ofFn (fun i : Fin N => seg (p i.castSucc) (p i.succ))

theorem chain_walk {N : ℕ} (p : Fin (N+1) → Point)
    (h : ∀ i : Fin N, (p i.castSucc).1 ≠ (p i.succ).1) :
    Walk (p 0) (p (Fin.last N)) (chain p) := by
  induction N with
  | zero => exact .nil _
  | succ n ih =>
    rw [chain,List.ofFn_succ]
    exact .cons (endpoints (h 0)) (ih (fun i => p i.succ) (fun i => h i.succ))

#print axioms trace_seg
#print axioms clear
#print axioms chain_walk
end
end Harborth.Arc
