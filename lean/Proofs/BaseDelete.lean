import BasePull
namespace Harborth.BasePaper.PL
open Harborth.MainConjecture Harborth.Upper Harborth.Ribbon
open scoped Classical
noncomputable section
variable {l m n : ℕ}

def marks (e d : Edge l m n) : Finset (V l m n) :=
  {(ends e).1,(ends e).2,(ends d).1,(ends d).2}

def chosen (p : Edge l m n × Edge l m n) :=
  Upper.Separate p.1 p.2 ∧ Fintype.equivFin _ p.1 < Fintype.equivFin _ p.2

theorem fourEnds {e d : Edge l m n} (h : Upper.Separate e d) : (marks e d).card = 4 := by
  have a : (ends e).1 ≠ (ends e).2 := fun he => edge_color _ (congrArg color he)
  have b : (ends d).1 ≠ (ends d).2 := fun he => edge_color _ (congrArg color he)
  obtain ⟨i,j,k,r⟩ := h
  simp [marks,Finset.card_insert_of_notMem,a,b,i,j,k,r]

def system (P : PL l m n) : IndepPairCrossingSystem l m n where
  P := {p : Edge l m n × Edge l m n // chosen p}
  ends := fun p => marks p.val.1 p.val.2
  card_ends := fun p => fourEnds p.property.1
  w := fun p => P.wt p.val.1 p.val.2

theorem half (P : PL l m n) (p : V l m n → Prop) :
    P.restricted p = ∑ r : {t : Edge l m n × Edge l m n // chosen t},
      if keeps p r.val.1 ∧ keeps p r.val.2 then P.wt r.val.1 r.val.2 else 0 := by
  let w (e d) := if keeps p e ∧ keeps p d then P.wt e d else 0
  let f (e d) := if chosen (e,d) then w e d else 0
  have sym (e d) : w e d = w d e := by
    simp only [w, and_comm (a := keeps p e),wt,number_symm (P.pathOf e) (P.pathOf d)]
  have split (e d) : w e d = f e d + f d e := by
    unfold f
    rw [← sym e d]
    by_cases h : P.wt e d = 0
    · simp [w,h]
    have s := P.sep h
    have r : Upper.Separate d e := ⟨s.1.symm,s.2.2.1.symm,s.2.1.symm,s.2.2.2.symm⟩
    have ne : e ≠ d := fun eq => s.1 (congrArg (fun x => (ends x).1) eq)
    rcases lt_or_gt_of_ne ((Fintype.equivFin _).injective.ne ne) with i|i <;>
      simp [chosen,s,r,i,i.not_gt]
  have sum : (∑ e, ∑ d, w e d) = 2 * ∑ e, ∑ d, f e d := by
    simp_rw [split, Finset.sum_add_distrib]
    rw [two_mul,Finset.sum_comm (f := fun d e => f e d)]
  change (∑ e, ∑ d, w e d) / 2 = _
  rw [sum,Nat.mul_div_cancel_left _ (by decide)]
  rw [← Fintype.sum_prod_type (fun t : Edge l m n × Edge l m n => f t.1 t.2)]
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro x hx
    exact if_neg (fun h => hx ⟨⟨x,h⟩,rfl⟩)
  intro x
  exact (if_pos x.property).symm

theorem total (P : PL l m n) : P.system.total = P.cr := by
  have h := P.half (fun _ => True)
  simp only [restricted,keeps,and_self,if_true] at h
  exact h.symm

theorem del (P : PL l m n) (v : V l m n) :
    P.system.del v = P.restricted (fun x => x ≠ v) := by
  rw [half,IndepPairCrossingSystem.del,Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [system,keeps,marks,ne_comm (a := v),and_assoc]


theorem delA (P : PL (l+1) m n) (v : Fin (l+1)) :
    Good l m n (P.system.delA v) := by
  let f : V l m n → V (l+1) m n := Sum.map v.succAbove (Sum.map id id)
  have inj : Function.Injective f := by
    rintro (a|b|c) (x|y|z) h <;> simp [f,Fin.succAbove_right_injective.eq_iff] at *
    all_goals assumption
  have col : ∀ a b, color (f a) ≠ color (f b) ↔ color a ≠ color b := by
    rintro (a|b|c) (x|y|z) <;> simp [f,color]
  refine ⟨P.pull f inj col, ?_⟩
  unfold IndepPairCrossingSystem.delA
  rw [del]
  apply pull_count
  rintro (a|b|c)
  · constructor
    · rintro ⟨(i|j|k),eq⟩ <;> rw [← eq] <;> simp [f,Fin.succAbove_ne]
    · intro h
      obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq (y := v) (x := a) (by simpa using h)
      exact ⟨.inl t,by simp [f,ht]⟩
  · exact ⟨by simp,fun _ => ⟨.inr (.inl b),rfl⟩⟩
  · exact ⟨by simp,fun _ => ⟨.inr (.inr c),rfl⟩⟩

theorem delB (P : PL l (m+1) n) (v : Fin (m+1)) :
    Good l m n (P.system.delB v) := by
  let f : V l m n → V l (m+1) n := Sum.map id (Sum.map v.succAbove id)
  have inj : Function.Injective f := by
    rintro (a|b|c) (x|y|z) h <;> simp [f,Fin.succAbove_right_injective.eq_iff] at *
    all_goals assumption
  have col : ∀ a b, color (f a) ≠ color (f b) ↔ color a ≠ color b := by
    rintro (a|b|c) (x|y|z) <;> simp [f,color]
  refine ⟨P.pull f inj col, ?_⟩
  unfold IndepPairCrossingSystem.delB
  rw [del]
  apply pull_count
  rintro (a|b|c)
  · exact ⟨by simp,fun _ => ⟨.inl a,rfl⟩⟩
  · constructor
    · rintro ⟨(i|j|k),eq⟩ <;> rw [← eq] <;> simp [f,Fin.succAbove_ne]
    · intro h
      obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq (y := v) (x := b) (by simpa using h)
      exact ⟨.inr (.inl t),by simp [f,ht]⟩
  · exact ⟨by simp,fun _ => ⟨.inr (.inr c),rfl⟩⟩

theorem delC (P : PL l m (n+1)) (v : Fin (n+1)) :
    Good l m n (P.system.delC v) := by
  let f : V l m n → V l m (n+1) := Sum.map id (Sum.map id v.succAbove)
  have inj : Function.Injective f := by
    rintro (a|b|c) (x|y|z) h <;> simp [f,Fin.succAbove_right_injective.eq_iff] at *
    all_goals assumption
  have col : ∀ a b, color (f a) ≠ color (f b) ↔ color a ≠ color b := by
    rintro (a|b|c) (x|y|z) <;> simp [f,color]
  refine ⟨P.pull f inj col, ?_⟩
  unfold IndepPairCrossingSystem.delC
  rw [del]
  apply pull_count
  rintro (a|b|c)
  · exact ⟨by simp,fun _ => ⟨.inl a,rfl⟩⟩
  · exact ⟨by simp,fun _ => ⟨.inr (.inl b),rfl⟩⟩
  · constructor
    · rintro ⟨(i|j|k),eq⟩ <;> rw [← eq] <;> simp [f,Fin.succAbove_ne]
    · intro h
      obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq (y := v) (x := c) (by simpa using h)
      exact ⟨.inr (.inr t),by simp [f,ht]⟩

theorem restrict {l m n} {w} (a : Chain.E l) (b : Chain.E m) (c : Chain.E n) (h : Good l m n w) :
    ∃ S : IndepPairCrossingSystem l m n, S.total = w ∧
      (∀ u, Good (l-1) m n (S.delA u)) ∧ (∀ v, Good l (m-1) n (S.delB v)) ∧
      (∀ t, Good l m (n-1) (S.delC t)) := by
  obtain ⟨P,rfl⟩ := h
  obtain ⟨i,rfl⟩ : ∃ i, l = i+1 := ⟨l-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, m = j+1 := ⟨m-1,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  exact ⟨P.system,P.total,P.delA,P.delB,P.delC⟩

#print axioms restrict
end
end Harborth.BasePaper.PL
