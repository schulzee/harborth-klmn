import UpperGeneric

namespace Harborth.Upper
noncomputable section

/-- Affine parametrization of the line through p and q. -/
def line (p q : Point) (t : ℝ) : Point :=
  ((1-t)*p.1+t*q.1, (1-t)*p.2+t*q.2)

def Meet (p q r s : Point) : Prop :=
  ∃ t u : ℝ, 0 < t ∧ t < 1 ∧ 0 < u ∧ u < 1 ∧ line p q t = line r s u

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
    (i : Fin 6 ↪ V l m n) (t u v : ℝ)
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

#print axioms meet_iff
#print axioms no_three
end
end Harborth.Upper
