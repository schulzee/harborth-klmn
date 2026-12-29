import Published567Polygon
import ArcSample

/-! §2. Replace a continuous path inside an open corridor by a simple
polygonal arc with the same endpoints. The proof first samples a finite
walk and then removes loops, without any genericity hypothesis. -/
namespace Harborth.Arc.Disks
open Harborth.Upper
noncomputable section
variable {U : Set Point} {x y : Point}

theorem erase {N : ℕ} (p : Fin (N+1) → Point)
    (inside : ∀ i : Fin N, _root_.segment ℝ (p i.castSucc) (p i.succ) ⊆ U)
    (ne : p 0 ≠ p (Fin.last N)) : ∃ S ⊆ U, Polygon (p 0) (p (Fin.last N)) S := by
  induction N with
  | zero => exact (ne rfl).elim
  | succ n ih =>
    let q : Fin (n+1) → Point := fun i => p i.castSucc
    have last : _root_.segment ℝ (q (Fin.last n)) (p (Fin.last (n+1))) ⊆ U :=
      inside (Fin.last n)
    by_cases eq : p 0 = q (Fin.last n)
    · rw [← eq] at last
      exact ⟨_,last,.straight ne⟩
    have earlier (i : Fin n) : _root_.segment ℝ (q i.castSucc) (q i.succ) ⊆ U :=
      inside i.castSucc
    obtain ⟨S,sub,h⟩ := ih q earlier eq
    obtain ⟨R,rs,k⟩ := h.extend (show q 0 ≠ p (Fin.last (n+1)) from ne)
    exact ⟨R,rs.trans (Set.union_subset sub last),k⟩

theorem corridor (op : IsOpen U) (p : _root_.Path x y) (inside : Set.range p ⊆ U)
    (ne : x ≠ y) : ∃ S ⊆ U, Polygon x y S := by
  obtain ⟨δ,pos,thick⟩ := (isCompact_range p.continuous).exists_thickening_subset_open op inside
  obtain ⟨N,q,_,first,last,mem,step⟩ := Harborth.Arc.sample (fun _ : Unit => ⇑p)
    (fun _ => p.continuous) (fun _ => 0) pos
  have a : q () 0 = x := (first ()).trans p.source
  have b : q () (Fin.last N) = y := (last ()).trans p.target
  have seg (i : Fin N) : _root_.segment ℝ (q () i.castSucc) (q () i.succ) ⊆ U := by
    have sub : _root_.segment ℝ (q () i.castSucc) (q () i.succ) ⊆ Metric.ball (q () i.castSucc) δ :=
      (convex_ball _ _).segment_subset (Metric.mem_ball_self pos)
        (Metric.mem_ball.mpr (by rw [dist_comm]; exact step () i))
    intro t ht
    obtain ⟨u,_,eq⟩ := mem () i.castSucc
    exact thick (Metric.mem_thickening_iff.mpr ⟨_,⟨u,eq⟩,Metric.mem_ball.mp (sub ht)⟩)
  simpa only [a,b] using erase (q ()) seg (by rwa [a,b])

#print axioms erase
#print axioms corridor
end
end Harborth.Arc.Disks
