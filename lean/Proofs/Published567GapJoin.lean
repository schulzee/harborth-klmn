import Published567Gaps
import Published567Polygon

/-! Glue straightened spans in parameter order. Each last piece
touches the earlier union only at the shared endpoint. -/
namespace Harborth.Arc.Disks
open Harborth.Upper
open scoped Classical
noncomputable section
variable {I : Type} {g : unitInterval → Point} {t : I → unitInterval}

lemma Gaps.before (it : Function.Injective t) {q p : Gaps t} (ne : q ≠ p)
    (le : t q.val.2 ≤ t p.val.2) : t q.val.2 ≤ t p.val.1 := by
  rcases p.property.2 q.val.2 with h|h
  · exact h
  have a := (p.property.2 q.val.1).resolve_right (q.property.1.trans_le le).not_ge
  have b := (q.property.2 p.val.1).resolve_right (p.property.1.trans_le h).not_ge
  exact (ne (Subtype.ext (Prod.ext (it (le_antisymm a b)) (it (le_antisymm le h))))).elim

private def prior (S : Gaps t → Set Point) (b : I) :=
  {x | ∃ p, t p.val.2 ≤ t b ∧ x ∈ S p}

variable [Finite I]

lemma take_last {a b : I} (ab : t a < t b) :
    ∃ c, Consecutive t c b := by
  let _ := Fintype.ofFinite I
  let T := Finset.univ.filter (fun i => t i < t b)
  obtain ⟨c,h,cmax⟩ := Finset.exists_max_image T t ⟨a,by simp [T,ab]⟩
  refine ⟨c,(Finset.mem_filter.mp h).2,fun k => or_iff_not_imp_right.mpr ?_⟩
  exact fun hk => cmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge hk⟩)

theorem gap_endpoint {a b : I} (ab : t a < t b) (i : I) :
    ∃ p : Gaps t, p.val.1 = i ∨ p.val.2 = i := by
  by_cases h : t a < t i
  · obtain ⟨c,hc⟩ := take_last h
    exact ⟨⟨(c,i),hc⟩,Or.inr rfl⟩
  let _ := Fintype.ofFinite I
  let T := Finset.univ.filter (fun j => t i < t j)
  have l := (le_of_not_gt h).trans_lt ab
  obtain ⟨c,hc,cmin⟩ := Finset.exists_min_image T t ⟨b,by simp [T,l]⟩
  refine ⟨⟨(i,c),(Finset.mem_filter.mp hc).2,fun k => or_iff_not_imp_left.mpr ?_⟩,Or.inl rfl⟩
  exact fun hk => cmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge hk⟩)

variable (ig : Function.Injective g) (it : Function.Injective t)
    (S : Gaps t → Set Point) (piece : ∀ p, Polygon (g (t p.val.1)) (g (t p.val.2)) (S p))
    (meet : ∀ p q, p ≠ q → S p ∩ S q ⊆
      (g '' Set.Icc (t p.val.1) (t p.val.2)) ∩ (g '' Set.Icc (t q.val.1) (t q.val.2)))
include ig it piece meet

theorem join_gaps_between {a b : I} (lo : ∀ i, t a ≤ t i)
    (hi : ∀ i, t i ≤ t b) (ab : t a < t b) :
    Polygon (g (t a)) (g (t b)) (⋃ p, S p) := by
  let _ := Fintype.ofFinite I
  let T (c : I) := Finset.univ.filter (fun i => t i ≤ t c)
  have aux (n : ℕ) (j : I) (aj : t a < t j) (size : (T j).card ≤ n) :
      Polygon (g (t a)) (g (t j)) (prior S j) := by
    induction n generalizing j with
    | zero =>
      have pos : 0 < (T j).card := Finset.card_pos.mpr ⟨j,by simp [T]⟩
      omega
    | succ n ih =>
      obtain ⟨c,hc⟩ := take_last aj
      let p : Gaps t := ⟨(c,j),hc⟩
      have eq : prior S j = prior S c ∪ S p := by
        ext x
        constructor
        · rintro ⟨q,le,hx⟩
          by_cases e : q = p
          · subst q; exact Or.inr hx
          exact Or.inl ⟨q,Gaps.before it e le,hx⟩
        rintro (⟨q,le,hx⟩|hx)
        · exact ⟨q,le.trans hc.1.le,hx⟩
        exact ⟨p,le_rfl,hx⟩
      rw [eq]
      rcases (lo c).eq_or_lt with h|h
      · have emp : prior S c = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          rintro _ ⟨q,le,_⟩
          exact q.property.1.not_ge ((le.trans_eq h.symm).trans (lo _))
        rw [emp,Set.empty_union,h];exact piece p
      have lt : (T c).card < (T j).card := by
        apply Finset.card_lt_card
        refine ⟨fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hi).2.trans hc.1.le⟩,?_⟩
        exact fun e => hc.1.not_ge (Finset.mem_filter.mp (e (show j ∈ T j by simp [T]))).2
      refine (ih c h (by omega)).join (piece p) ?_
      rintro x ⟨q,le,hx⟩ hp
      have ne : q ≠ p := by rintro rfl; exact hc.1.not_ge le
      obtain ⟨⟨u,hu,rfl⟩,v,hv,e⟩ := meet q p ne ⟨hx,hp⟩
      exact congrArg g (le_antisymm (hu.2.trans le) (hv.1.trans_eq (ig e)))
  have full : (⋃ p, S p) = prior S b := by
    ext x
    simp only [Set.mem_iUnion,prior,Set.mem_ofPred_eq]
    exact ⟨fun ⟨p,h⟩ => ⟨p,hi _,h⟩,fun ⟨p,_,h⟩ => ⟨p,h⟩⟩
  rw [full]; exact aux _ _ ab le_rfl

theorem join_gaps {a b : I} (lo : t a = 0) (hi : t b = 1) :
    Polygon (g 0) (g 1) (⋃ p, S p) := by
  rw [← lo,← hi]
  exact join_gaps_between ig it S piece meet (by rw [lo]; exact fun i => unitInterval.nonneg _)
    (by rw [hi]; exact fun i => unitInterval.le_one _) (by rw [lo,hi];exact zero_lt_one)

#print axioms gap_endpoint
#print axioms join_gaps
end
end Harborth.Arc.Disks
