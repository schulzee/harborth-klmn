import PencilSpectralSplit
import PencilSpectralSweep
namespace Harborth.BasePaper.Pencil.Spectrum
open Harborth.Upper Harborth.Ribbon
open scoped Classical
noncomputable section
variable {a b c : ℕ} {s t : Segment} {p q r x y : Ribbon.Point} {ss tt : List Segment}
    (K : Type) [Field K] [CharP K 2]

lemma lead_eq (hp : interior s p) (ha : endpoint s x) (ht : Touch t s x)
    (hl : p.1 ≠ t.l) (hr : p.1 ≠ t.r) :
    Segment.score K t (lead s p hp x) = Segment.score K t s := by
  rcases ht with h|⟨h,_,hj⟩
  · rw [lead_clear K hp ha h hl hr,h.value K]
  · rw [lead_joint K hp ha hj hl hr, if_pos h]

lemma lead_zero (hp : interior s p) (ha : side s x y) (ht : Touch t s y)
    (hl : p.1 ≠ t.l) (hr : p.1 ≠ t.r) :
    Segment.score K t (lead s p hp x) = 0 := by
  rcases ht with h|⟨h,_,hj⟩
  · exact lead_clear K hp (side_left ha) h hl hr
  · rw [lead_joint K hp (side_left ha) hj hl hr, if_neg (joint_ends hj ha h)]

lemma before_score {u : Segment} {l : List Segment}
    (h : ss ++ s::tt = u::l) (ht : Touch t u q) (hc : ∀ v ∈ l, Segment.Clear t v)
    (hp : interior s p) (walk : Walk q x ss) (ha : side s x y)
    (hl : p.1 ≠ t.l) (hr : p.1 ≠ t.r) :
    ((ss ++ [lead s p hp x]).map (Segment.score K t)).sum =
    ((ss ++ s::tt).map (Segment.score K t)).sum := by
  have hh : Touch t s x ∧ ∀ v ∈ tt, Segment.Clear t v := by
    cases ss with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      rw [← walk_nil walk]
      exact ⟨ht,hc⟩
    | cons a as =>
      simp only [List.cons_append,List.cons.injEq] at h
      rw [← h.2] at hc
      exact ⟨.inl (hc _ (by simp)),fun v hv => hc v (by simp [hv])⟩
  have tail : (tt.map (Segment.score K t)).sum = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact (hh.2 _ hv).value K
  simp [List.map_append,tail,lead_eq K hp (side_left ha) hh.1 hl hr]

lemma after_score {u : Segment} {l : List Segment}
    (h : (ss ++ s::tt).reverse = u::l) (ht : Touch t u r) (hc : ∀ v ∈ l, Segment.Clear t v)
    (hp : interior s p) (walk : Walk y r tt) (ha : side s x y)
    (hl : p.1 ≠ t.l) (hr : p.1 ≠ t.r) :
    ((ss ++ [lead s p hp x]).map (Segment.score K t)).sum = 0 := by
  have hh : Touch t s y ∧ ∀ v ∈ ss, Segment.Clear t v := by
    rw [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at h
    cases tt with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      rw [walk_nil walk]
      exact ⟨ht,fun v hv => hc v (by simpa)⟩
    | cons w ws =>
      have hh : (w::ws).reverse ≠ [] := by simp
      generalize (w::ws).reverse = ll at h hh
      cases ll with
      | nil => contradiction
      | cons a as =>
        simp only [List.cons_append,List.cons.injEq] at h
        rw [← h.2] at hc
        exact ⟨.inl (hc _ (by simp)),fun v hv => hc v (by simp [hv])⟩
  have tail : (ss.map (Segment.score K t)).sum = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact (hh.2 _ hv).value K
  simp [List.map_append,tail,lead_zero K hp ha hh.1 hl hr]

variable (D : Drawing a b c) {e d : E a b c}

lemma truncated (h : D.pathOf d = ss ++ s::tt) (hp : interior s p) (hg : Generic D p.1)
    (ha : side s x y) (hw : Walk (D.pos (ends d).1) x ss) (hw' : Walk y (D.pos (ends d).2) tt)
    (ne : e ≠ d) (nm : ¬Meet D e d) :
    interaction K (D.pathOf e) (ss ++ [lead s p hp x]) =
      if ordered D (ends d).1 e d then 1 else 0 := by
  have hd : incident (ends d).1 d := .inl rfl
  by_cases h1 : incident (ends d).1 e
  · obtain ⟨u,l,eq,_,ab,ht⟩ := head_star D h1 hd ne
    have he : ss ++ s::tt = u::l := by
      rw [← h]; simpa [other,TripArc.Stars.pathOf] using eq
    simp only [ordered,h1,hd,true_and]
    rw [← star_order D h1 hd ne]
    unfold TripArc.Stars.matrix
    rw [h]
    unfold interaction
    refine congrArg List.sum (List.map_congr_left fun t mt => ?_)
    exact before_score K he (ht t mt) (ab _ mt) hp hw ha (hg e t mt).1 (hg e t mt).2
  rw [if_neg (show ¬ordered D (ends d).1 e d from fun H => h1 H.1)]
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp hz
  by_cases h2 : incident (ends d).2 e
  · obtain ⟨u,l,eq,_,ab,ht⟩ := head_star D h2 (show incident (ends d).2 d from .inr rfl) ne
    have he : (ss ++ s::tt).reverse = u::l := by
      have neq : (ends d).2 ≠ (ends d).1 := fun eh => edge_color d (congrArg color eh.symm)
      rw [← h]; simpa [other,neq,D.rev _ _ (edge_color d),TripArc.Stars.pathOf] using eq
    exact after_score K he (ht t mt) (ab _ mt) hp hw' ha (hg e t mt).1 (hg e t mt).2
  have sep : Upper.Separate e d := by unfold incident at h1 h2; unfold Upper.Separate; grind
  have hc := independent sep nm t mt
  rw [h] at hc
  apply List.sum_eq_zero
  intro w mw
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mw
  rcases List.mem_append.mp mq with m|m
  · exact (hc _ (List.mem_append_left _ m)).value K
  obtain rfl := List.mem_singleton.mp m
  exact lead_clear K hp (side_left ha) (hc _ (by simp)) (hg e t mt).1 (hg e t mt).2

#print axioms truncated
end
end Harborth.BasePaper.Pencil.Spectrum
