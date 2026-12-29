import ArcApprox
import ArcConvert
import ArcUpper
import HarborthTwo

/-! Theorem 1.1(a) of K2mn, using arbitrary simple continuous arcs.
The polygonal subdivision is only an intermediate object. A disjoint
pair stays disjoint; on each other independent pair the odd indicator
is at most one. Thus there is no need to preserve the number of points
of intersection during the approximation. -/
namespace Harborth.Arc
open Harborth.Two Harborth.Two.GridModel Harborth.Ribbon Harborth.MainConjecture
open scoped Classical
variable {m n : ℕ}

theorem no_hits {ss tt : List Segment}
    (h : ∀ s ∈ ss, ∀ t ∈ tt, Disjoint (trace s) (trace t)) : number ss tt = 0 := by
  have no (s) (a : s ∈ ss) (t) (b : t ∈ tt) : ¬ Segment.Proper s t := by
    rintro ⟨x,u,v,eq,_⟩
    apply Set.disjoint_left.mp (h s a t b) (mem_trace ⟨u.1.le,u.2.le⟩)
    rw [eq]
    exact mem_trace ⟨v.1.le,v.2.le⟩
  unfold number
  apply List.sum_eq_zero
  intro k hk
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hk
  apply List.sum_eq_zero
  intro j hj
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hj
  exact if_neg (no s hs t ht)

theorem lower (D : Drawing m n) (hm : 0 < m) (hn : 0 < n) : H 2 m n ≤ count D := by
  obtain ⟨N,⟨M⟩⟩ := build D
  obtain ⟨P,cover⟩ := Harborth.Arc.convert M
  choose perm h using P.order_exists
  let G : GridModel.Drawing m n := ⟨P.pos, P.inj, P.pieces, fun e a =>
    Walk.cons (Ribbon.Straight.endpoints (P.span e a)) (P.path e a), P.independent, perm, h⟩
  obtain ⟨c,X,hv,hh,hc⟩ := Support.enumerate (lab m n) G.odd G.odd_symm
    (fun e f u => (of_decide_eq_true u).1)
  have data : Support.Data (lab m n) X ordinary G.rotation G.matrix :=
    ⟨hv,G.dead,fun e f u => (G.active e f u).trans (hh e f).symm,G.order⟩
  let R : RibbonData (lab m n) X :=
    ⟨ordinary,ord_inj,ord_a,ord_b,G.rotation,fun A bal cl => by
      rw [← Support.decompose ord_inj ord_a ord_b data cl]
      exact G.contraction bal cl⟩
  apply (two_lower R hm hn).trans
  rw [← Nat.mul_div_cancel_left c (by decide : 0 < 2), ← hc]
  apply Nat.div_le_div_right
  refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun d _ => ?_
  split
  · next a =>
      obtain ⟨f,odd⟩ := of_decide_eq_true a
      have meet : hits D e d := by
        refine ⟨f,fun hd => ?_⟩
        have z : number (G.pieces e) (G.pieces d) = 0 := by
          apply no_hits
          intro s hs t ht
          obtain ⟨i,rfl⟩ := cover e s hs
          obtain ⟨j,rfl⟩ := cover d t ht
          exact M.far e d f hd i j
        simp [z] at odd
      rw [if_pos meet]
  · exact Nat.zero_le _

theorem formula (m n : ℕ) : H 2 m n = z m * z n + n * z m + m * z n := by
  have a (k : ℕ) : 2*k/2 = k := by omega
  simp only [H,show z 2 = 0 from rfl,a]
  ring

theorem k2mn (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    cr m n = H 2 m n ∧ Upper.rectilinear 2 m n = H 2 m n ∧
    H 2 m n = z m * z n + n * z m + m * z n ∧ H 2 m n = Z (m+2) (n+2) - m*n := by
  refine ⟨?_,Two.straight hm hn,formula m n,(dimS_two_eq_H_nat m n).2.symm⟩
  apply IsLeast.csInf_eq
  exact ⟨attained m n,by rintro k ⟨D,rfl⟩; exact lower D hm hn⟩

#print axioms lower
#print axioms k2mn
end Harborth.Arc
