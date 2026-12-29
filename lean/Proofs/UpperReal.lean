import UpperSegments
import UpperEdges

/-!
# The straight-line upper bound with open segments
Edges are oriented once by the cyclic order of parts. Crossings are counted
by taking half of the total over ordered pairs of disjoint edges. A drawing
is in general position and must have no unrelated vertex on an edge line.
-/
namespace Harborth.Upper
open Harborth.MainConjecture
noncomputable section
variable {l m n : ℕ}

def Separate (e d : Edge l m n) : Prop :=
  (ends e).1 ≠ (ends d).1 ∧ (ends e).1 ≠ (ends d).2 ∧
  (ends e).2 ≠ (ends d).1 ∧ (ends e).2 ≠ (ends d).2

def Intersects (f : Place l m n) (e d : Edge l m n) : Prop :=
  Separate e d ∧ Meet (segment f e).1 (segment f e).2 (segment f d).1 (segment f d).2

lemma edge_color (e : Edge l m n) : color (ends e).1 ≠ color (ends e).2 := by
  rcases e with x | (y|z) <;> simp [ends,color]

lemma intersects_iff {f : Place l m n} (h : Valid f) (e d : Edge l m n) :
    Intersects f e d ↔ Cross (segment f e).1 (segment f e).2 (segment f d).1 (segment f d).2 := by
  have aux (s : Separate e d) :
      Meet (segment f e).1 (segment f e).2 (segment f d).1 (segment f d).2 ↔
      Cross (segment f e).1 (segment f e).2 (segment f d).1 (segment f d).2 :=
    meet_iff (h.2 _ _ _ (edge_color d) s.1 s.2.1)
      (h.2 _ _ _ (edge_color e) s.1.symm s.2.2.1.symm)
  refine ⟨fun ⟨s,m⟩ => (aux s).mp m, ?_⟩
  intro x
  have ne : Separate e d := by
    have neg := x.1
    simp only [segment] at neg
    by_contra n
    unfold Separate at n
    push Not at n
    have diag (p q : Point) : det p q p = 0 := by simp [det]
    have endp (p q : Point) : det p q q = 0 := by simp [det,mul_comm]
    have he := n (by intro he; rw [he,diag,zero_mul] at neg; exact lt_irrefl _ neg)
      (by intro he; rw [he,endp,zero_mul] at neg; exact lt_irrefl _ neg)
      (by intro he; rw [he,diag,mul_zero] at neg; exact lt_irrefl _ neg)
    rw [he,endp,mul_zero] at neg
    exact lt_irrefl _ neg
  exact ⟨ne,(aux ne).mpr x⟩

def crossings (f : Place l m n) : ℕ := by
  classical
  exact (∑ e, ∑ d, if Intersects f e d then 1 else 0) / 2

theorem crossings_eq {f : Place l m n} (h : Valid f) : crossings f = count f := by
  classical
  have eq : (∑ e, ∑ d, if Intersects f e d then 1 else 0) = pairs (segment f) (segment f) := by
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases p : Intersects f e d
    · simp [p,bit,(intersects_iff h e d).mp p]
    · simp [p,bit,mt (intersects_iff h e d).mpr p]
  unfold crossings
  rw [eq,ordered_count]
  omega

def rectilinear (l m n : ℕ) : ℕ :=
  sInf {k | ∃ f : Place l m n, Valid f ∧ General f ∧ crossings f = k}

theorem rectilinear_eq (l m n : ℕ) : rectilinear l m n = rect l m n := by
  rw [← genericRect_eq]
  unfold rectilinear genericRect
  congr 1
  ext k
  constructor
  · rintro ⟨f,h,g,rfl⟩
    exact ⟨f,h,g,(crossings_eq h).symm⟩
  · rintro ⟨f,h,g,rfl⟩
    exact ⟨f,h,g,crossings_eq h⟩

theorem witness (l m n : ℕ) :
    ∃ f : Place l m n, Valid f ∧ General f ∧ crossings f = H l m n := by
  obtain ⟨g,v,j,k⟩ := perturb (valid_place l m n)
  exact ⟨g,v,j,(crossings_eq v).trans (k.trans (count_place l m n))⟩

theorem rectilinear_le (l m n : ℕ) : rectilinear l m n ≤ H l m n :=
  (rectilinear_eq l m n).trans_le (rect_le l m n)

#print axioms witness
#print axioms rectilinear_le
end
end Harborth.Upper
