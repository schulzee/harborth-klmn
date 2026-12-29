import PencilMeetDefs

namespace Harborth.BasePaper.Pencil
open Harborth.Upper Harborth.Ribbon 
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {l m n a b c w : ℕ}
    (L : Nodes K l m n) (D : TripArc.Stars l m n)

open Harborth.TripArc

def excess (e d : Edge l m n) := if Meet D e d ∧ D.wt e d = 0 then 1 else 0
abbrev Extra := Σ p : Selected l m n, Fin (excess D p.val.1 p.val.2)

theorem full_le (P : TripArc.Drawing l m n)
    (support : ∀ e d, Meet D e d → hits P e d) :
    D.cr + Fintype.card (Extra D) ≤ count P := by
  rw [← hits_card D,← P.total]
  change _ ≤ ∑ p : Selected l m n, P.wt p.val.1 p.val.2
  simp only [Hits,Extra,Fintype.card_sigma,Fintype.card_fin,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  let e := p.val.1
  let d := p.val.2
  change D.wt e d + excess D e d ≤ P.wt e d
  have lt : D.wt e d < 2 := by unfold Stars.wt; split <;> omega
  by_cases h : Meet D e d
  · simp only [excess,h,true_and,Drawing.wt,if_pos (support _ _ h)]
    split <;> omega
  · have z : D.wt e d = 0 := by
      by_contra nz
      have s := Stars.sep nz
      rw [Stars.wt,if_pos s] at nz
      exact h ⟨s,by omega⟩
    simp [excess,z,h]

open Harborth.TripArc.Dart in
theorem full_stars (P : TripArc.Drawing l m n) :
    ∃ D : Stars l m n, D.cr + Fintype.card (Extra D) ≤ count P := by
  obtain ⟨N,⟨M⟩⟩ := Dart.build P
  refine ⟨make M,full_le _ P ?_⟩
  have path (e : Edge l m n) : (make M).pathOf e = whole M (forward e) := by
    change pieces M (ends e).1 (ends e).2 = _
    rw [pieces,dif_pos (edge_color e)]
    rfl
  rintro e d ⟨s,h⟩
  refine ⟨s,?_⟩
  intro dis
  rw [path,path,far_whole M (by rw [edge_forward,edge_forward]; exact dis)] at h
  exact (lt_irrefl 0) h

def extraIdx (h : D.cr + Fintype.card (Extra D) ≤ w) (p : Extra D) : Fin w :=
  ⟨D.cr + (Fintype.equivFin _ p).val,by have := (Fintype.equivFin _ p).isLt; omega⟩

lemma extra_inj (h : D.cr + Fintype.card (Extra D) ≤ w) :
    Function.Injective (extraIdx D h) := by
  intro p q eq
  apply (Fintype.equivFin _).injective
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))

#print axioms full_stars
end
end Harborth.BasePaper.Pencil
