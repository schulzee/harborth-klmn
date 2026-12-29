import PencilSpectralTrim
import PencilSpectralCorners
namespace Harborth.BasePaper.Pencil.Spectrum
open Harborth.Upper Harborth.Ribbon
open scoped Classical
noncomputable section
variable {a b c : ℕ} {s t : Segment} {p q r : Ribbon.Point} {ss tt : List Segment}

lemma separate_ends (h : Segment.Separate s t) (hp : endpoint s p) (hq : endpoint t p) : False := by
  rcases hp with hp|hp <;> rcases hq with hq|hq
  · exact h.ll (congrArg Prod.fst (hp.trans hq.symm))
  · exact h.lr (congrArg Prod.fst (hp.trans hq.symm))
  · exact h.rl (congrArg Prod.fst (hp.trans hq.symm))
  · exact h.rr (congrArg Prod.fst (hp.trans hq.symm))

lemma walk_unique (h : Walk p q ss) (g : Walk p r ss) : q = r := by
  induction h with
  | nil => cases g; rfl
  | @cons a b c s ss side tail ih =>
    cases g with
    | @cons _ b' _ _ _ side' rest =>
      have ne : s.left ≠ s.right := fun h' => s.lt.ne (congrArg Prod.fst h')
      have eq : b = b' := by grind
      rw [eq] at tail ih
      exact ih rest

lemma front {p q} (h : Walk p q ss) (ne : p ≠ q) : ∃ s l, ss = s::l ∧ endpoint s p := by
  cases h with
  | nil => contradiction
  | @cons a b c s l side tail => exact ⟨s,l,rfl,side.imp And.left And.left⟩

def Touch (s t : Segment) (p : Ribbon.Point) :=
  Segment.Clear s t ∨ (endpoint s p ∧ ∃ b, Segment.Joint s t b)

lemma head_contact {b : Bool} (h : Pair (s::ss) (t::tt) b)
    (ne : s::ss ≠ t::tt) (hs : endpoint s p) (ht : endpoint t p) :
    Apart (s::ss) tt ∧ ∀ u ∈ s::ss, Touch u t p := by
  have hc : ¬ Segment.Separate s t := fun h => separate_ends h hs ht
  generalize he : s::ss = l at h
  generalize hf : t::tt = m at h
  cases h with
  | diag => exact (ne (he.trans hf.symm)).elim
  | apart h => exact (hc (h _ (he ▸ List.mem_cons_self) _ (hf ▸ List.mem_cons_self)).1).elim
  | @meet as bs cs ds x y b contact clear localClear =>
    cases as with
    | cons a as =>
      simp only [List.cons_append,List.cons.injEq] at he
      exact (hc (clear _ (by simp [he.1]) _ (hf ▸ List.mem_cons_self)).1).elim
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      cases cs with
      | cons c cs =>
        simp only [List.cons_append,List.cons.injEq] at hf
        exact (hc (localClear _ (by simp) _ (by simp [hf.1])).1).elim
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at hf
        obtain ⟨rfl,rfl⟩ := hf
        obtain h|h := contact
        · constructor
          · intro u hu v hv
            rcases List.mem_cons.mp hu with rfl|hu
            · exact localClear _ (by simp) _ hv
            exact clear _ hu _ (List.mem_cons_of_mem _ hv)
          · intro u hu
            rcases List.mem_cons.mp hu with rfl|hu
            · exact .inr ⟨hs,_,h⟩
            exact .inl (clear _ hu _ List.mem_cons_self)
        · exact (hc h.1).elim

variable (D : Drawing a b c)

lemma head_star {e d : E a b c} {v : Vertex a b c}
    (he : incident v e) (hd : incident v d) (hne : e ≠ d) :
    ∃ s l, D.pieces v (other v d) = s::l ∧ endpoint s (D.pos v) ∧
      Apart (D.pathOf e) l ∧ ∀ t ∈ D.pathOf e, Touch t s (D.pos v) := by
  obtain ⟨ie,ce⟩ := other_incident he
  obtain ⟨id,cd⟩ := other_incident hd
  have diff : other v e ≠ other v d := by
    intro eq
    rw [← eq] at id
    exact hne (unique_edge he hd ie id (fun eq => ce (congrArg color eq)))
  have pv := D.path _ _ ce
  have qv := D.path _ _ cd
  have ne : D.pieces v (other v e) ≠ D.pieces v (other v d) := by
    intro eq
    rw [eq] at pv
    exact diff (D.inj (walk_unique pv qv))
  obtain ⟨u,us,hu,pu⟩ := front pv (D.inj.ne (fun eq => ce (congrArg color eq)))
  obtain ⟨s,l,hs,ps⟩ := front qv (D.inj.ne (fun eq => cd (congrArg color eq)))
  have h := D.spokes _ _ _ ce cd diff
  rw [hu,hs] at h ne
  obtain ⟨a,b⟩ := head_contact h ne pu ps
  have mem (t) (ht : t ∈ D.pathOf e) : t ∈ u::us := by
    rw [← hu]
    rcases he with rfl|rfl
    · simpa [other,TripArc.Stars.pathOf] using ht
    · have neq : (ends e).2 ≠ (ends e).1 := fun eq => edge_color e (congrArg color eq.symm)
      simpa [other,neq,D.rev _ _ (edge_color e),TripArc.Stars.pathOf] using ht
  exact ⟨s,l,hs,ps,fun t ht => a _ (mem t ht),fun t ht => b _ (mem t ht)⟩
end
end Harborth.BasePaper.Pencil.Spectrum
