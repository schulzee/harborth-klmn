import TripDeleteBase
import BaseDelete

/-! Pull continuous drawings back along three part injections. Use the same
choice of one orientation per independent edge pair as the PL proof. -/
namespace Harborth.TripArc
open Harborth.Upper Harborth.MainConjecture
open Harborth.BasePaper.PL (chosen marks fourEnds keeps)
open scoped Classical
noncomputable section
variable {l m n i j k : ℕ}

namespace Drawing
variable (P : Drawing l m n) (a : Fin i ↪ Fin l) (b : Fin j ↪ Fin m) (c : Fin k ↪ Fin n)

def vertices : V i j k ↪ V l m n := a.sumMap (b.sumMap c)
def edges : Edge i j k ↪ Edge l m n :=
  (a.prodMap b).sumMap ((b.prodMap c).sumMap (c.prodMap a))

theorem ends_map (e : Edge i j k) :
    ends (edges a b c e) = (vertices a b c (ends e).1, vertices a b c (ends e).2) := by
  rcases e with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> rfl

theorem sep_map (e d : Edge i j k) : Separate (edges a b c e) (edges a b c d) ↔ Separate e d := by
  simp only [Separate, ends_map, ne_eq, (vertices a b c).injective.eq_iff]

def pull : Drawing i j k where
  pos := P.pos ∘ vertices a b c
  inj := P.inj.comp (vertices a b c).injective
  arc := P.arc ∘ edges a b c
  cont _ := P.cont _
  simple _ := P.simple _
  start e := by simp only [Function.comp_apply, P.start, ends_map]
  finish e := by simp only [Function.comp_apply, P.finish, ends_map]
  noVertex e v h g := P.noVertex _ _
    (by rw [ends_map]; exact (vertices a b c).injective.ne h)
    (by rw [ends_map]; exact (vertices a b c).injective.ne g)
  incident e d h g z u v := by
    have t := P.incident _ _ ((edges a b c).injective.ne h) (mt (sep_map a b c e d).mp g) z u v
    rw [ends_map] at t
    exact t
  once e d h := P.once _ _ ((sep_map a b c e d).mpr h)
  noTriple e d g h x y := P.noTriple _ _ _ ((sep_map a b c e d).mpr h)
    ((sep_map a b c d g).mpr x) ((sep_map a b c e g).mpr y)

theorem pull_hits (e d : Edge i j k) :
    hits (P.pull a b c) e d ↔ hits P (edges a b c e) (edges a b c d) := by
  rw [hits, hits, sep_map]
  rfl

theorem edge_range (e : Edge l m n) :
    e ∈ Set.range (edges a b c) ↔ keeps (· ∈ Set.range (vertices a b c)) e := by
  constructor
  · rintro ⟨d,rfl⟩
    rw [keeps, ends_map]
    exact ⟨Set.mem_range_self _,Set.mem_range_self _⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    rcases e with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ <;>
      rcases x with x | x | x <;> rcases y with y | y | y <;>
      simp [vertices,ends] at hx hy
    · exact ⟨.inl (x,y), by subst p q; rfl⟩
    · exact ⟨.inr (.inl (x,y)), by subst p q; rfl⟩
    · exact ⟨.inr (.inr (x,y)), by subst p q; rfl⟩

def wt (e d : Edge l m n) : ℕ := if hits P e d then 1 else 0

theorem wt_symm (e d : Edge l m n) : P.wt e d = P.wt d e := by
  have sym {e d : Edge l m n} (h : hits P e d) : hits P d e :=
    ⟨⟨h.1.1.symm,h.1.2.2.1.symm,h.1.2.1.symm,h.1.2.2.2.symm⟩,fun t => h.2 t.symm⟩
  simp only [wt, show hits P e d ↔ hits P d e from ⟨sym,sym⟩]

def restricted (p : V l m n → Prop) :=
  (∑ e, ∑ d, if keeps p e ∧ keeps p d then P.wt e d else 0) / 2

theorem pull_count (p : V l m n → Prop) (ran : ∀ x, x ∈ Set.range (vertices a b c) ↔ p x) :
    count (P.pull a b c) = P.restricted p := by
  have iff (e) : e ∈ Set.range (edges a b c) ↔ keeps p e := by
    rw [edge_range]
    simp only [keeps, ran]
  have inside (e) := (iff _).mp (Set.mem_range_self e)
  unfold count restricted
  congr 1
  apply Fintype.sum_of_injective _ (edges a b c).injective
  · intro e he
    simp [mt (iff e).mpr he]
  intro e
  apply Fintype.sum_of_injective _ (edges a b c).injective
  · intro d hd
    simp [mt (iff d).mpr hd]
  intro d
  simp only [inside, and_self, if_true, wt, pull_hits]

def system (P : Drawing l m n) : IndepPairCrossingSystem l m n where
  P := {p : Edge l m n × Edge l m n // chosen p}
  ends := fun p => marks p.val.1 p.val.2
  card_ends := fun p => fourEnds p.property.1
  w := fun p => P.wt p.val.1 p.val.2

theorem half (P : Drawing l m n) (p : V l m n → Prop) :
    P.restricted p = ∑ r : {t : Edge l m n × Edge l m n // chosen t},
      if keeps p r.val.1 ∧ keeps p r.val.2 then P.wt r.val.1 r.val.2 else 0 := by
  let w (e d) := if keeps p e ∧ keeps p d then P.wt e d else 0
  let f (e d) := if chosen (e,d) then w e d else 0
  have sym (e d) : w e d = w d e := by
    simp only [w, and_comm (a := keeps p e),P.wt_symm e d]
  have split (e d) : w e d = f e d + f d e := by
    unfold f
    rw [← sym e d]
    by_cases h : P.wt e d = 0
    · simp [w,h]
    have s : Separate e d := (of_not_not (fun he => h (if_neg he : P.wt e d = 0))).1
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

theorem total (P : Drawing l m n) : P.system.total = count P := by
  have h := P.half (fun _ => True)
  simp only [restricted,keeps,and_self,if_true] at h
  exact h.symm

theorem del (P : Drawing l m n) (v : V l m n) :
    P.system.del v = P.restricted (fun x => x ≠ v) := by
  rw [half,IndepPairCrossingSystem.del,Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [system,keeps,marks,ne_comm (a := v),and_assoc]


theorem delA (P : Drawing (l+1) m n) (v : Fin (l+1)) :
    Good l m n (P.system.delA v) := by
  refine ⟨P.pull v.succAboveEmb (.refl _) (.refl _), ?_⟩
  unfold IndepPairCrossingSystem.delA
  rw [del]
  apply pull_count
  rintro (a|b|c)
  · constructor
    · rintro ⟨(i|j|k),eq⟩ <;> rw [← eq] <;> simp [vertices,Fin.succAbove_ne]
    · intro h
      obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq (y := v) (x := a) (by simpa using h)
      exact ⟨.inl t,by simp [vertices,ht]⟩
  · exact ⟨by simp,fun _ => ⟨.inr (.inl b),rfl⟩⟩
  · exact ⟨by simp,fun _ => ⟨.inr (.inr c),rfl⟩⟩

theorem delB (P : Drawing l (m+1) n) (v : Fin (m+1)) :
    Good l m n (P.system.delB v) := by
  refine ⟨P.pull (.refl _) v.succAboveEmb (.refl _), ?_⟩
  unfold IndepPairCrossingSystem.delB
  rw [del]
  apply pull_count
  rintro (a|b|c)
  · exact ⟨by simp,fun _ => ⟨.inl a,rfl⟩⟩
  · constructor
    · rintro ⟨(i|j|k),eq⟩ <;> rw [← eq] <;> simp [vertices,Fin.succAbove_ne]
    · intro h
      obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq (y := v) (x := b) (by simpa using h)
      exact ⟨.inr (.inl t),by simp [vertices,ht]⟩
  · exact ⟨by simp,fun _ => ⟨.inr (.inr c),rfl⟩⟩

theorem delC (P : Drawing l m (n+1)) (v : Fin (n+1)) :
    Good l m n (P.system.delC v) := by
  refine ⟨P.pull (.refl _) (.refl _) v.succAboveEmb, ?_⟩
  unfold IndepPairCrossingSystem.delC
  rw [del]
  apply pull_count
  rintro (a|b|c)
  · exact ⟨by simp,fun _ => ⟨.inl a,rfl⟩⟩
  · exact ⟨by simp,fun _ => ⟨.inr (.inl b),rfl⟩⟩
  · constructor
    · rintro ⟨(i|j|k),eq⟩ <;> rw [← eq] <;> simp [vertices,Fin.succAbove_ne]
    · intro h
      obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq (y := v) (x := c) (by simpa using h)
      exact ⟨.inr (.inr t),by simp [vertices,ht]⟩

end Drawing

/-- No parity hypothesis is needed for the restriction itself. -/
theorem restrict_pos {l m n} {w} (a : 0 < l) (b : 0 < m) (c : 0 < n) (h : Good l m n w) :
    ∃ S : IndepPairCrossingSystem l m n, S.total = w ∧
      (∀ u, Good (l-1) m n (S.delA u)) ∧ (∀ v, Good l (m-1) n (S.delB v)) ∧
      (∀ t, Good l m (n-1) (S.delC t)) := by
  obtain ⟨P,rfl⟩ := h
  obtain ⟨i,rfl⟩ : ∃ i, l = i+1 := ⟨l-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, m = j+1 := ⟨m-1,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  exact ⟨P.system,P.total,P.delA,P.delB,P.delC⟩

theorem restrict {l m n} {w} (a : Chain.E l) (b : Chain.E m) (c : Chain.E n) (h : Good l m n w) :
    ∃ S : IndepPairCrossingSystem l m n, S.total = w ∧
      (∀ u, Good (l-1) m n (S.delA u)) ∧ (∀ v, Good l (m-1) n (S.delB v)) ∧
      (∀ t, Good l m (n-1) (S.delC t)) :=
  restrict_pos a.1 b.1 c.1 h

#print axioms Drawing.pull_count
#print axioms restrict_pos
#print axioms restrict
end
end Harborth.TripArc
