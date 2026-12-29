import TripTwoIndex
import HarborthArc

/-! Count-preserving conversions both ways. The four phantom cells receive
    affine paths for bookkeeping only; none represents a graph edge. -/
namespace Harborth.TripArc
open Harborth.Upper Harborth.Two Harborth.Two.GridModel Harborth.Two.Support
open Harborth.TripArc.TwoIndex
open scoped Classical
noncomputable section
variable {m n : ℕ}

def liftPaths (D : Drawing 2 m n) : Cell m n → unitInterval → Point :=
  Function.extend gridEdge (fun e => D.arc e ∘ direction e) (Arc.affineArc D.pos)

lemma on_live (D : Drawing 2 m n) (e : Edge 2 m n) :
    liftPaths D (gridEdge e) = D.arc e ∘ direction e := grid_inj.extend_apply _ _ e

lemma on_dead (D : Drawing 2 m n) {u : Cell m n} (h : ¬ Arc.realEdge u) :
    liftPaths D u = Arc.affineArc D.pos u := by
  apply Function.extend_apply'
  rintro ⟨e,rfl⟩
  exact h (live_grid e)

lemma lift_range (D : Drawing 2 m n) (e : Edge 2 m n) :
    Set.range (liftPaths D (gridEdge e)) = Set.range (D.arc e) := by
  rw [on_live,dir_range]

def toGrid (D : Drawing 2 m n) : Arc.Drawing m n where
  pos := D.pos
  inj := D.inj
  arc := liftPaths D
  cont := by
    intro u
    by_cases h : Arc.realEdge u
    · obtain ⟨e,rfl⟩ := live_cover h
      rw [on_live]
      exact (D.cont e).comp (dir_cont e)
    · rw [on_dead D h]
      unfold Arc.affineArc Upper.line
      fun_prop
  simple := by
    intro u h
    obtain ⟨e,rfl⟩ := live_cover h
    rw [on_live]
    exact (D.simple e).comp (dir_bij e).1
  start := by
    intro u
    by_cases h : Arc.realEdge u
    · obtain ⟨e,rfl⟩ := live_cover h
      rw [on_live]
      rcases dir_cases e with ⟨p,q,a⟩ | ⟨p,q,a⟩ <;> simp [p,a,D.start,D.finish]
    · rw [on_dead D h,Arc.affine_start]
  finish := by
    intro u
    by_cases h : Arc.realEdge u
    · obtain ⟨e,rfl⟩ := live_cover h
      rw [on_live]
      rcases dir_cases e with ⟨p,q,a⟩ | ⟨p,q,a⟩ <;> simp [q,a,D.start,D.finish]
    · rw [on_dead D h,Arc.affine_finish]
  noVertex := by
    intro u h v p q
    obtain ⟨e,rfl⟩ := live_cover h
    rw [lift_range]
    rcases oriented e with ⟨a,b⟩|⟨a,b⟩ <;> rw [a] at p <;> rw [b] at q
    · exact D.noVertex e v p q
    · exact D.noVertex e v q p
  incident := by
    intro u v hu hv ne h z a b
    obtain ⟨e,rfl⟩ := live_cover hu
    obtain ⟨d,rfl⟩ := live_cover hv
    rw [lift_range] at a b
    have hz := D.incident e d (fun he => ne (congrArg gridEdge he))
      (mt (free_iff e d).mpr h) z a b
    rcases oriented e with ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q]
    · exact hz
    · exact hz.symm
  once := by
    intro u v h
    obtain ⟨e,rfl⟩ := live_cover (e:=u) h.2.2.1
    obtain ⟨d,rfl⟩ := live_cover (e:=v) h.2.2.2.1
    rw [lift_range,lift_range]
    exact D.once e d ((free_iff e d).mp h)
  noTriple := by
    intro u v w a b c
    obtain ⟨e,rfl⟩ := live_cover (e:=u) a.2.2.1
    obtain ⟨d,rfl⟩ := live_cover (e:=v) b.2.2.1
    obtain ⟨g,rfl⟩ := live_cover (e:=w) b.2.2.2.1
    simp only [lift_range]
    exact D.noTriple e d g ((free_iff e d).mp a) ((free_iff d g).mp b) ((free_iff e g).mp c)

def ofGrid (G : Arc.Drawing m n) : Drawing 2 m n where
  pos := G.pos
  inj := G.inj
  arc e := G.arc (gridEdge e) ∘ direction e
  cont e := (G.cont _).comp (dir_cont e)
  simple e := (G.simple _ (live_grid e)).comp (dir_bij e).1
  start := by
    intro e
    rcases dir_cases e with ⟨p,q,a⟩ | ⟨p,q,a⟩ <;> simp [p,q,a,G.start,G.finish]
  finish := by
    intro e
    rcases dir_cases e with ⟨p,q,a⟩ | ⟨p,q,a⟩ <;> simp [p,q,a,G.start,G.finish]
  noVertex := by
    intro e v a b
    rw [dir_range]
    apply G.noVertex _ (live_grid e) v <;> rcases oriented e with ⟨p,q⟩ | ⟨p,q⟩ <;>
      simp [p,q,a,b]
  incident := by
    intro e d ne h z a b
    rw [dir_range] at a b
    have hz := G.incident _ _ (live_grid e) (live_grid d) (grid_inj.ne ne)
      (mt (free_iff e d).mp h) z a b
    rcases oriented e with ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q] at hz
    · exact hz
    · exact hz.symm
  once := by
    intro e d h
    rw [dir_range,dir_range]
    exact G.once _ _ ((free_iff e d).mpr h)
  noTriple := by
    intro e d g a b c
    simp only [dir_range]
    exact G.noTriple _ _ _ ((free_iff e d).mpr a) ((free_iff d g).mpr b) ((free_iff e g).mpr c)

theorem toGrid_count (D : Drawing 2 m n) : Arc.count (toGrid D) = count D :=
  count_iff D _ (lift_range D)

theorem ofGrid_count (G : Arc.Drawing m n) : count (ofGrid G) = Arc.count G :=
  (count_iff (ofGrid G) G (fun e => (dir_range e (G.arc (gridEdge e))).symm)).symm

theorem range_two (m n : ℕ) :
    Set.range (@count 2 m n) = Set.range (@Arc.count m n) := by
  ext k
  constructor
  · rintro ⟨D,rfl⟩
    exact ⟨toGrid D,toGrid_count D⟩
  · rintro ⟨G,rfl⟩
    exact ⟨ofGrid G,ofGrid_count G⟩

theorem cr_two (m n : ℕ) : cr 2 m n = Arc.cr m n :=
  congrArg sInf (range_two m n)

open Harborth.MainConjecture

theorem lower_two (D : Drawing 2 m n) (hm : 0 < m) (hn : 0 < n) : H 2 m n ≤ count D := by
  rw [← toGrid_count D]
  exact Arc.lower _ hm hn

theorem attained_two (m n : ℕ) : ∃ D : Drawing 2 m n, count D = H 2 m n :=
  by
    obtain ⟨G,h⟩ := Arc.attained m n
    exact ⟨ofGrid G,(ofGrid_count G).trans h⟩

theorem k2mn (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    cr 2 m n = H 2 m n ∧ Upper.rectilinear 2 m n = H 2 m n ∧
    H 2 m n = z m * z n + n * z m + m * z n ∧ H 2 m n = Z (m+2) (n+2) - m*n := by
  rw [cr_two]
  exact Arc.k2mn m n hm hn

#print axioms lower_two
#print axioms attained_two
#print axioms k2mn
#print axioms toGrid_count
#print axioms ofGrid_count
#print axioms cr_two
end
end Harborth.TripArc
