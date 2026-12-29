import PencilStars

/-! Ordered and unordered sums on the actual crossings of a regular drawing. -/
namespace Harborth.BasePaper.Pencil
open Harborth.Upper Harborth.Ribbon
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {l m n : ℕ} (D : TripArc.Stars l m n)

abbrev Selected (l m n : ℕ) := {p : Edge l m n × Edge l m n // PL.chosen p}
abbrev Hits := Σ p : Selected l m n, Fin (D.wt p.val.1 p.val.2)

lemma hits_card : Fintype.card (Hits D) = D.cr := by
  unfold Hits
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  let w (e d) := D.wt e d
  let f (e d) := if PL.chosen (e,d) then w e d else 0
  have sym (e d) : w e d = w d e := D.wt_symm e d
  have split (e d) : w e d = f e d + f d e := by
    unfold f
    rw [← sym e d]
    by_cases h : D.wt e d = 0
    · simp [w,h]
    have s := TripArc.Stars.sep h
    have r : Upper.Separate d e := ⟨s.1.symm,s.2.2.1.symm,s.2.1.symm,s.2.2.2.symm⟩
    have ne : e ≠ d := fun eq => s.1 (congrArg (fun x => (ends x).1) eq)
    rcases lt_or_gt_of_ne ((Fintype.equivFin _).injective.ne ne) with i|i <;>
      simp [PL.chosen,s,r,i,i.not_gt]
  have sum : (∑ e, ∑ d, w e d) = 2 * ∑ e, ∑ d, f e d := by
    simp_rw [split, Finset.sum_add_distrib]
    rw [two_mul,Finset.sum_comm (f := fun d e => f e d)]
  symm
  change (∑ e, ∑ d, w e d) / 2 = _
  rw [sum,Nat.mul_div_cancel_left _ (by decide)]
  rw [← Fintype.sum_prod_type (fun t : Edge l m n × Edge l m n => f t.1 t.2)]
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro x hx
    exact if_neg (fun h => hx ⟨⟨x,h⟩,rfl⟩)
  intro x
  exact (if_pos x.property).symm



def hitIdx : Fin D.cr ≃ Hits D := (Fintype.equivFinOfCardEq (hits_card D)).symm

def ep (i : Fin D.cr) := (hitIdx D i).1.val

lemma crossing_sum (F : Edge l m n → Edge l m n → K) :
    (∑ e, ∑ d, F e d * (D.wt e d : K)) =
    ∑ i : Fin D.cr, (F (ep D i).1 (ep D i).2 + F (ep D i).2 (ep D i).1) := by
  let w (e d) := F e d * (D.wt e d : K)
  have sw (e d) : w e d = (if PL.chosen (e,d) then w e d else 0) +
      (if PL.chosen (d,e) then w e d else 0) := by
    by_cases h : D.wt e d = 0
    · simp [w,h]
    have s := TripArc.Stars.sep h
    have r : Upper.Separate d e := ⟨s.1.symm,s.2.2.1.symm,s.2.1.symm,s.2.2.2.symm⟩
    have ne : e ≠ d := fun eq => s.1 (congrArg (fun x => (ends x).1) eq)
    rcases lt_or_gt_of_ne ((Fintype.equivFin _).injective.ne ne) with i|i <;>
      simp [PL.chosen,s,r,i,i.not_gt]
  let G (e d) := if PL.chosen (e,d) then w e d + w d e else 0
  calc
    _ = ∑ e, ∑ d, G e d := by
      change (∑ e, ∑ d, w e d) = _
      conv => lhs; arg 2; ext e; arg 2; ext d; rw [sw]
      simp only [G,ite_add_zero,Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
    _ = ∑ p : Selected l m n, (w p.val.1 p.val.2 + w p.val.2 p.val.1) := by
      rw [← Fintype.sum_prod_type (fun p : Edge l m n × Edge l m n => G p.1 p.2)]
      symm
      apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
      · intro x hx
        exact if_neg (fun h => hx ⟨⟨x,h⟩,rfl⟩)
      intro x
      exact (if_pos x.property).symm
    _ = _ := by
      have h := (hitIdx D).sum_comp
        (fun i : Hits D => F i.1.val.1 i.1.val.2 + F i.1.val.2 i.1.val.1)
      unfold ep
      rw [h, Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro p _
      have sym : D.wt p.val.2 p.val.1 = D.wt p.val.1 p.val.2 := D.wt_symm _ _
      simp [w,sym,nsmul_eq_mul]; ring
#print axioms crossing_sum
end
end Harborth.BasePaper.Pencil
