import Harborth.Statement
import Harborth.UpperBound.Placement
import Harborth.UpperBound.GeneralPosition

/-!
# Open segments
Two open segments meet exactly if the determinant test holds (`meet_iff`). So `straightCrossings`
is the count of a valid placement (`crossings_eq`), and some placement in general position has
`H l m n` crossings (`Upper.witness`). Paper: Proposition `prop:upper`, Corollary `cor:rect`.
-/

/-! ### Segments -/
section
namespace Harborth.Upper
noncomputable section

lemma det_line (p q r s : Point) (t : ℝ) :
    det p q (line r s t) = (1-t)*det p q r + t*det p q s := by
  simp only [det,line]; ring

lemma det_self (p q : Point) (t : ℝ) : det p q (line p q t) = 0 := by
  simp only [det,line]; ring

lemma quotient_open {x y : ℝ} (h : x*y < 0) :
    (0 < x / (x-y) ∧ x/(x-y) < 1) ∧ x-y ≠ 0 := by
  rcases mul_neg_iff.mp h with ⟨a,b⟩ | ⟨a,b⟩
  · have hpos : 0 < x - y := by linarith
    exact ⟨⟨div_pos a hpos, (div_lt_one hpos).mpr (by linarith)⟩, hpos.ne'⟩
  · have hneg : x - y < 0 := by linarith
    exact ⟨⟨div_pos_of_neg_of_neg a hneg, (div_lt_iff_of_neg hneg).mpr (by linarith)⟩, hneg.ne⟩

theorem Cross.meet {p q r s : Point} (h : Cross p q r s) : Meet p q r s := by
  obtain ⟨⟨a,b⟩,ne⟩ := quotient_open h.1
  obtain ⟨⟨c,d⟩,ne'⟩ := quotient_open h.2
  refine ⟨_,_,a,b,c,d,?_⟩
  have denom : det p q r - det p q s = -(det r s p - det r s q) := by
    unfold det; ring
  rw [denom, div_neg]
  ext <;> simp only [line] <;> field_simp <;> unfold det <;> ring

private lemma opposite {a b t : ℝ} (ha : a ≠ 0) (h : (1-t)*a + t*b = 0)
    (ht : 0 < t) (ht' : t < 1) : a*b < 0 := by
  have hpos : 0 < (1-t)*(a^2) := mul_pos (by linarith) (sq_pos_of_ne_zero ha)
  apply neg_of_mul_neg_right _ ht.le
  calc
    t * (a*b) = -((1-t)*a^2) := by linear_combination a*h
    _ < 0 := neg_lt_zero.mpr hpos

theorem meet_iff {p q r s : Point} (a : det r s p ≠ 0) (b : det p q r ≠ 0) :
    Meet p q r s ↔ Cross p q r s := by
  refine ⟨?_, Cross.meet⟩
  rintro ⟨t,u,ht,ht',hu,hu',h⟩
  constructor
  · apply opposite a _ ht ht'
    rw [← det_line, h, det_self]
  · apply opposite b _ hu hu'
    rw [← det_line, ← h, det_self]

theorem no_three {l m n} {f : Place l m n} (h : General f)
    (i : Fin 6 ↪ Vertex l m n) (t u v : ℝ)
    (h₁ : line (f (i 0)) (f (i 1)) t = line (f (i 4)) (f (i 5)) v)
    (h₂ : line (f (i 2)) (f (i 3)) u = line (f (i 4)) (f (i 5)) v) : False := by
  have e₁ := det_self (f (i 0)) (f (i 1)) t
  have e₂ := det_self (f (i 2)) (f (i 3)) u
  rw [h₁, det_line] at e₁
  rw [h₂, det_line] at e₂
  apply h.2 i
  simp only [bracket,Function.comp_apply]
  linear_combination (det (f (i 2)) (f (i 3)) (f (i 5)) - det (f (i 2)) (f (i 3)) (f (i 4)))*e₁ -
    (det (f (i 0)) (f (i 1)) (f (i 5)) - det (f (i 0)) (f (i 1)) (f (i 4)))*e₂

end
end Harborth.Upper
end

/-! ### Crossings -/
section
namespace Harborth.Upper
open Harborth.Formula
noncomputable section
variable {l m n : ℕ}

def Intersects (f : Place l m n) (e d : Edge l m n) : Prop :=
  Independent e d ∧ Meet (segment f e).1 (segment f e).2 (segment f d).1 (segment f d).2

lemma edge_color (e : Edge l m n) : color (ends e).1 ≠ color (ends e).2 := by
  rcases e with x | (y|z) <;> simp [ends,color]

lemma intersects_iff {f : Place l m n} (h : Valid f) (e d : Edge l m n) :
    Intersects f e d ↔ Cross (segment f e).1 (segment f e).2 (segment f d).1 (segment f d).2 := by
  have aux (s : Independent e d) :
      Meet (segment f e).1 (segment f e).2 (segment f d).1 (segment f d).2 ↔
      Cross (segment f e).1 (segment f e).2 (segment f d).1 (segment f d).2 :=
    meet_iff (h.2 _ _ _ (edge_color d) s.1 s.2.1)
      (h.2 _ _ _ (edge_color e) s.1.symm s.2.2.1.symm)
  refine ⟨fun ⟨s,m⟩ => (aux s).mp m, ?_⟩
  intro x
  have ne : Independent e d := by
    have neg := x.1
    simp only [segment] at neg
    by_contra n
    unfold Independent at n
    push Not at n
    have diag (p q : Point) : det p q p = 0 := by simp [det]
    have endp (p q : Point) : det p q q = 0 := by simp [det,mul_comm]
    have he := n (by intro he; rw [he,diag,zero_mul] at neg; exact lt_irrefl _ neg)
      (by intro he; rw [he,endp,zero_mul] at neg; exact lt_irrefl _ neg)
      (by intro he; rw [he,diag,mul_zero] at neg; exact lt_irrefl _ neg)
    rw [he,endp,mul_zero] at neg
    exact lt_irrefl _ neg
  exact ⟨ne,(aux ne).mpr x⟩

theorem crossings_eq {f : Place l m n} (h : Valid f) : straightCrossings f = count f := by
  classical
  have eq : (∑ e : Edge l m n, ∑ d : Edge l m n,
      if Independent e d ∧ Meet (f (ends e).1) (f (ends e).2) (f (ends d).1) (f (ends d).2)
      then 1 else 0) = pairs (segment f) (segment f) := by
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases p : Independent e d ∧ Meet (f (ends e).1) (f (ends e).2) (f (ends d).1) (f (ends d).2)
    · have q : Intersects f e d := p
      simp [p,bit,(intersects_iff h e d).mp q]
    · have q : ¬ Intersects f e d := p
      simp [p,bit,mt (intersects_iff h e d).mpr q]
  unfold straightCrossings
  rw [eq,ordered_count]
  omega

theorem witness (l m n : ℕ) :
    ∃ f : Place l m n, Valid f ∧ General f ∧ straightCrossings f = H l m n := by
  obtain ⟨g,v,j,k⟩ := perturb (valid_place l m n)
  exact ⟨g,v,j,(crossings_eq v).trans (k.trans (count_place l m n))⟩

end
end Harborth.Upper
end
