import ArcCut
import ArcSets
import ArcTube

namespace Harborth.Arc
open Harborth.Two Harborth.Two.GridModel Harborth.Upper

variable {m n : ℕ}

private theorem radius (D : Drawing m n) :
    ∃ r : ℝ, 0 < r ∧ (∀ e, realEdge e → r < dist (D.arc e 1) (D.arc e 0)) ∧
      ∀ e d, Disjoint (Set.range (D.arc e)) (Set.range (D.arc d)) →
        ∀ a ∈ Set.range (D.arc e), ∀ b ∈ Set.range (D.arc d), 2*r < dist a b := by
  let R (e : E m n) := Set.range (D.arc e)
  have hc (e) : IsCompact (R e) := isCompact_range (D.cont e)
  obtain ⟨s,hs,sep⟩ := gap R R hc hc (fun e d => Disjoint (R e) (R d)) (fun _ _ h => h)
  obtain ⟨t,ht,ends⟩ := gap (fun e => {D.arc e 1}) (fun d => {D.arc d 0})
    (fun _ => isCompact_singleton) (fun _ => isCompact_singleton)
    (fun e d => e = d ∧ realEdge e) (by
      rintro e _ ⟨rfl,he⟩
      rw [Set.disjoint_singleton, D.finish, D.start]
      exact D.inj.ne (fun h => edge_color he (congrArg color h.symm)))
  refine ⟨min s t, lt_min hs ht, ?_, ?_⟩
  · intro e he
    have b := ends e e ⟨rfl,he⟩ _ rfl _ rfl
    exact (min_le_right s t).trans_lt (by linarith)
  · intro e d h a ha b hb
    linarith [sep e d h a ha b hb, min_le_left s t]

private theorem sibling_start (D : Drawing m n) {e d : E m n} (h : siblings e d) :
    realEdge e ∧ realEdge d ∧ D.arc e 0 = D.arc d 0 ∧
    ∀ z, z ∈ Set.range (D.arc e) → z ∈ Set.range (D.arc d) → z = D.arc e 0 := by
  obtain ⟨i,j,k,hjk,rfl,rfl⟩ := h
  have he := ordinary_live i j
  have hd := ordinary_live i k
  refine ⟨he,hd,by rw [D.start, D.start]; rfl, ?_⟩
  intro z hz hw
  have ne : (ordinary i,j) ≠ (ordinary i,k) := fun h => hjk (congrArg Prod.snd h)
  rcases D.incident _ _ he hd ne (fun g => g.1 rfl) z hz hw with h|h
  · exact h.trans (D.start _).symm
  · rw [h] at hw
    exact (D.noVertex _ hd _ (fun eq => edge_color he (congrArg color eq.symm))
      (target_inj.ne hjk) hw).elim

private theorem spoke_le {p q z : Point} {r : ℝ} (h : dist q p = r)
    (hz : z ∈ _root_.segment ℝ p q) : dist z p ≤ r := by
  rw [segment_eq_image'] at hz
  obtain ⟨θ,⟨h0,h1⟩,rfl⟩ := hz
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0,
    ← dist_eq_norm, ← h]
  exact mul_le_of_le_one_left dist_nonneg h1

/-- Use one common radius, and the last exit of each arc from its start ball.
    A radial replacement preserves disjointness of disjoint independent edges.
    A retained tail does not meet any other replacement at the same B star. -/
theorem trim (D : Drawing m n) :
    ∃ t : E m n → unitInterval,
      (∀ e d, free e d → Disjoint (Set.range (D.arc e)) (Set.range (D.arc d)) →
        Disjoint (fullSet D t e) (fullSet D t d)) ∧
      (∀ e d, siblings e d → Disjoint (tailSet D t e) (fullSet D t d)) := by
  obtain ⟨r,hr,ends,sep⟩ := radius D
  have exit (e) : ∃ t : unitInterval, realEdge e →
      dist (D.arc e t) (D.arc e 0) = r ∧
      ∀ u : unitInterval, t < u → r < dist (D.arc e u) (D.arc e 0) := by
    by_cases he : realEdge e
    · obtain ⟨t,ht⟩ := cut (D.arc e) (D.cont e) hr (ends e he)
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun h => (he h).elim⟩
  choose t ht using exit
  have close (e) (he : realEdge e) (z) (hz : z ∈ fullSet D t e) :
      ∃ a ∈ Set.range (D.arc e), dist z a ≤ r := by
    rcases hz with hz | ⟨u,_,rfl⟩
    · exact ⟨_,⟨0,rfl⟩,spoke_le (ht e he).1 hz⟩
    · exact ⟨_,⟨u,rfl⟩,by simpa using hr.le⟩
  refine ⟨t,?_,?_⟩
  · intro e d h dis
    apply Set.disjoint_left.mpr
    intro z hz hw
    obtain ⟨a,ha,da⟩ := close e h.2.2.1 z hz
    obtain ⟨b,hb,db⟩ := close d h.2.2.2.1 z hw
    rw [dist_comm] at da
    linarith [sep e d dis a ha b hb, dist_triangle a z b]
  · intro e d h
    obtain ⟨he,hd,eq,only⟩ := sibling_start D h
    apply Set.disjoint_left.mpr
    rintro z ⟨u,hu,rfl⟩ hw
    have far : r ≤ dist (D.arc e u) (D.arc e 0) := by
      rcases (show t e ≤ u from hu).eq_or_lt with rfl|lt
      · exact (ht e he).1.ge
      · exact ((ht e he).2 u lt).le
    have mem : D.arc e u ∈ Set.range (D.arc d) := by
      rcases hw with hw|⟨v,_,hv⟩
      · rw [eq] at far
        exact ⟨t d,(spoke_hits hr (ht d hd).1 hw far).symm⟩
      · exact ⟨v,hv⟩
    have same := only _ ⟨u,rfl⟩ mem
    rw [same,dist_self] at far
    exact hr.not_ge far

#print axioms trim
end Harborth.Arc
