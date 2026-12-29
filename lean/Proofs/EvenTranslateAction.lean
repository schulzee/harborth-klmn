import EvenTranslateBin
namespace Harborth.EvenStage.OrderOne.Shift
open Polynomial
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}

def action (A : Array4 K[X] m n) : Array4 K[X] m n := fun f g k l =>
  ∑ i, (∑ j, A i j k l * bin K j.val g.val) * bin K i.val f.val

lemma column {c : I m → K[X]} (h : ∀ f : I m, ∑ i, c i * bin K i.val f.val = 0) :
    ∀ i, c i = 0 := by
  classical
  by_contra! hn
  let t := Finset.univ.filter fun i => c i ≠ 0
  obtain ⟨f,hf,top⟩ := t.exists_max_image Fin.val (by
    obtain ⟨i,hi⟩ := hn
    exact ⟨i,by simp [t,hi]⟩)
  have z := h f
  rw [Finset.sum_eq_single_of_mem f (Finset.mem_univ _),bin_one,mul_one] at z
  · exact (Finset.mem_filter.mp hf).2 z
  · intro i _ ne
    by_cases e : c i = 0
    · rw [e,zero_mul]
    have lt := top i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
    rw [bin_zero _ _ (lt_of_le_of_ne lt (fun h => ne (Fin.ext h))),mul_zero]

lemma action_ne {A : Array4 K[X] m n} (h : A ≠ 0) : action A ≠ 0 := by
  intro e
  apply h
  funext i j k l
  exact column (c:=fun j => A i j k l) (fun g =>
    column (c:=fun i => ∑ j, A i j k l * bin K j.val g.val) (fun f =>
      congrFun (congrFun (congrFun (congrFun e f) g) k) l) i) j

lemma action_alt [CharP K 2] {A : Array4 K[X] m n} (h : Alt4 A) : Alt4 (action A) := by
  constructor
  · intro f g k l
    simp only [action,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      by rw [h.1 j i k l]; ring
  intro f k
  let B (i j : I m) := A i j k k * bin K j.val f.val * bin K i.val f.val
  let C (i j : I m) := if i < j then B i j else 0
  have e (i j) : B i j = C i j + C j i := by
    rcases lt_trichotomy i j with lt|eq|gt
    · simp [C,lt,lt.not_gt]
    · subst j; simp [B,C,h.2]
    · simp [C,gt,gt.not_gt,B,h.1 i j k k]; ring
  simp only [action,Finset.sum_mul]
  change (∑ i, ∑ j, B i j) = 0
  simp only [e,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => C j i),CharTwo.add_self_eq_zero]

lemma action_eval (A : Array4 K[X] m n) (x y z w : K) :
    val (action A) (C x) (C y) (C z) (C w) = val A (C x + X) (C y + X) (C z) (C w) := by
  rw [← switch_val,← switch_val A]
  unfold val switch
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [action,Finset.sum_mul,← bin_sum,Finset.mul_sum]
  let B (fg ij : I m × I m) := A ij.1 ij.2 k l * bin K ij.2.val fg.2.val *
    bin K ij.1.val fg.1.val * C z ^ k.val * C w ^ l.val * C x ^ fg.1.val * C y ^ fg.2.val
  have e := Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=B)
  simp only [Fintype.sum_prod_type,B] at e
  rw [e]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

#print axioms action_eval
end
end Harborth.EvenStage.OrderOne.Shift
