import TripStarsHalf
import ArcSample
import ArcTube
import ArcCut
import ArcPerturb

namespace Harborth.TripArc.Dart
open Harborth.Upper
variable {l m n : ℕ}

def siblings (e d : H l m n) := src e = src d ∧ edge e ≠ edge d

def tailSet (D : Drawing l m n) (t : H l m n → unitInterval) (e : H l m n) :=
  half D e '' Set.Ici (t e)

def fullSet (D : Drawing l m n) (t : H l m n → unitInterval) (e : H l m n) :=
  _root_.segment ℝ (half D e 0) (half D e (t e)) ∪ tailSet D t e

private theorem radius (D : Drawing l m n) :
    ∃ r : ℝ, 0 < r ∧ (∀ e, r < dist (half D e 1) (half D e 0)) ∧
      ∀ e d, Disjoint (Set.range (half D e)) (Set.range (half D d)) →
        ∀ a ∈ Set.range (half D e), ∀ b ∈ Set.range (half D d), 2*r < dist a b := by
  let R (e : H l m n) := Set.range (half D e)
  have hc (e) : IsCompact (R e) := isCompact_range (cont D e)
  obtain ⟨s,hs,sep⟩ := Arc.gap R R hc hc (fun e d => Disjoint (R e) (R d)) (fun _ _ h => h)
  obtain ⟨t,ht,ends⟩ := Arc.gap (fun e => {half D e 1}) (fun d => {half D d 0})
    (fun _ => isCompact_singleton) (fun _ => isCompact_singleton)
    (fun e d => e = d) (by
      rintro e _ rfl
      rw [Set.disjoint_singleton, start]
      intro eq
      exact one_ne_zero (half_vertex D e _ 1 eq).2)
  refine ⟨min s t, lt_min hs ht, ?_, ?_⟩
  · intro e
    have b := ends e e rfl _ rfl _ rfl
    exact (min_le_right s t).trans_lt (by linarith)
  · intro e d h a ha b hb
    linarith [sep e d h a ha b hb, min_le_left s t]

private theorem sibling_start (D : Drawing l m n) {e d : H l m n} (h : siblings e d) :
    half D e 0 = half D d 0 ∧
    ∀ z, z ∈ Set.range (half D e) → z ∈ Set.range (half D d) → z = half D e 0 := by
  refine ⟨by rw [start, start, h.1], ?_⟩
  rintro z ⟨t,rfl⟩ ⟨u,he⟩
  rw [(contact D h.2 (share h.1) he.symm).2.1]

private theorem spoke_le {p q z : Point} {r : ℝ} (h : dist q p = r)
    (hz : z ∈ _root_.segment ℝ p q) : dist z p ≤ r := by
  rw [segment_eq_image'] at hz
  obtain ⟨θ,⟨h0,h1⟩,rfl⟩ := hz
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0,
    ← dist_eq_norm, ← h]
  exact mul_le_of_le_one_left dist_nonneg h1

/-- Use one common radius, and the last exit of each arc from its start ball.
    A radial replacement preserves disjointness of disjoint independent edges.
    A retained tail does not meet any other replacement at the same left star. -/
theorem trim (D : Drawing l m n) :
    ∃ t : H l m n → unitInterval,
      (∀ e d, Disjoint (Set.range (half D e)) (Set.range (half D d)) →
        Disjoint (fullSet D t e) (fullSet D t d)) ∧
      (∀ e d, siblings e d → Disjoint (tailSet D t e) (fullSet D t d)) := by
  obtain ⟨r,hr,ends,sep⟩ := radius D
  choose t ht using fun e => Arc.cut (half D e) (cont D e) hr (ends e)
  have close (e) (z) (hz : z ∈ fullSet D t e) :
      ∃ a ∈ Set.range (half D e), dist z a ≤ r := by
    rcases hz with hz | ⟨u,_,rfl⟩
    · exact ⟨_,⟨0,rfl⟩,spoke_le (ht e).1 hz⟩
    · exact ⟨_,⟨u,rfl⟩,by simpa using hr.le⟩
  refine ⟨t,?_,?_⟩
  · intro e d dis
    apply Set.disjoint_left.mpr
    intro z hz hw
    obtain ⟨a,ha,da⟩ := close e z hz
    obtain ⟨b,hb,db⟩ := close d z hw
    rw [dist_comm] at da
    linarith [sep e d dis a ha b hb, dist_triangle a z b]
  · intro e d h
    obtain ⟨eq,only⟩ := sibling_start D h
    apply Set.disjoint_left.mpr
    rintro z ⟨u,hu,rfl⟩ hw
    have far : r ≤ dist (half D e u) (half D e 0) := by
      rcases (show t e ≤ u from hu).eq_or_lt with rfl|lt
      · exact (ht e).1.ge
      · exact ((ht e).2 u lt).le
    have mem : half D e u ∈ Set.range (half D d) := by
      rcases hw with hw|⟨v,_,hv⟩
      · rw [eq] at far
        exact ⟨t d,(Arc.spoke_hits hr (ht d).1 hw far).symm⟩
      · exact ⟨v,hv⟩
    have same := only _ ⟨u,rfl⟩ mem
    rw [same,dist_self] at far
    exact hr.not_ge far

#print axioms trim
end Harborth.TripArc.Dart
