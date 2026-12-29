import Published567Radii
import RealTierGeometryPaths
import Mathlib.Topology.Subpath

namespace Harborth.Arc.Disks
open Harborth.Upper Harborth.EvenStage.RealTierGeometry
noncomputable section
variable {I : Type} {f : I → unitInterval → Point} {t : I → unitInterval} {r : ℝ}

lemma line {x y : Point} (ne : x ≠ y) : Collar.Arc x y (_root_.segment ℝ x y) := by
  let g (v : ℝ) := x + v • (y-x)
  have inj : Function.Injective g := by
    intro u v eq
    exact smul_left_injective ℝ (sub_ne_zero.mpr ne.symm) (add_left_cancel eq)
  rw [segment_eq_image']
  simpa [g] using Collar.graph g (by unfold g; fun_prop) inj 0 1 zero_lt_one

lemma piece {g : unitInterval → Point} (cont : Continuous g) (inj : Function.Injective g)
    {u v : unitInterval} (h : u < v) :
    Collar.Arc (g u) (g v) (g '' Set.Icc u v) := by
  let e : _root_.Path (g 0) (g 1) := ⟨⟨g,cont⟩,rfl,rfl⟩
  refine ⟨e.subpath u v,?_,e.range_subpath_of_le u v h.le⟩
  intro x y eq
  have he := congrArg Subtype.val (inj (show g (Set.Icc.convexComb u v x) =
    g (Set.Icc.convexComb u v y) from eq))
  change (1-(x:ℝ))*u.val+x.val*v.val=(1-(y:ℝ))*u.val+y.val*v.val at he
  apply Subtype.ext
  apply mul_right_cancel₀ (sub_ne_zero.mpr (show u.val < v.val from h).ne')
  linarith

theorem Ports.path (p : Ports f t r) (A : Arms f) (i : I) :
    Collar.Arc (f i 0) (f i 1) (revised f t i) := by
  have ne : f i 0 ≠ f i (t i) := (A.simple i).ne (p.time i).1.ne
  have b : Collar.Arc (f i (t i)) (f i 1) (tail f t i) := by
    have eq : Set.Icc (t i) 1 = Set.Ici (t i) := by
      ext u; exact ⟨fun h => h.1,fun h => ⟨h,unitInterval.le_one u⟩⟩
    rw [tail,← eq]
    exact piece (A.cont i) (A.simple i) (p.time i).2
  exact (line ne).trans b fun _ e h => p.attach e h

lemma Ports.original (p : Ports f t r) (i : I) {z : Point} (e : z ∈ revised f t i)
    (h : z ≠ f i 0) (hit : ∃ j, i ≠ j ∧ z ∈ revised f t j) :
    ∃ u, t i < u ∧ f i u = z := by
  obtain ⟨j,ne,hj⟩ := hit
  have m : z ∈ Set.range (f i) ∩ Set.range (f j) := by
    rw [← p.preserve ne]
    exact ⟨e,hj⟩
  obtain ⟨u,rfl⟩ := m.1
  have lt : 0 < u := lt_of_le_of_ne (unitInterval.nonneg _) (fun a => h (congrArg (f i) a.symm))
  exact ⟨u,p.early i j ne u lt m.2,rfl⟩

#print axioms Ports.path
#print axioms Ports.original
end
end Harborth.Arc.Disks
