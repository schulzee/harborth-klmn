import NineMatchDefs
import OrderFreeCollision

/-! Simultaneous collisions. First impose the same nonzero difference
on every pair. Then send this difference to zero, after cancelling it from
the singular weights. All other scaled weights specialize to zero. -/
namespace Harborth.EvenStage.Nine.Limit
open Harborth.Paper1 Harborth.OrderFree.Collision Finset
noncomputable section
variable {K ι : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {u v x y : Ix → K} {O : Finset Ix}
set_option maxHeartbeats 1800000

omit [CharP K 2] in
lemma weight_spec (ind : AlgebraicIndependent (ZMod 2) u)
    (h : ∀ i, Spec u v (x i) (y i)) (i : Ix)
    (hy : ∀ j, j ≠ i → y i ≠ y j) :
    Spec u v (lagrangeWeight x i) (lagrangeWeight y i) := by
  exact (Spec.prod (univ.erase i) (fun j _ => (h i).sub (h j))).inv ind
    (prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (hy j (mem_erase.mp hj).1))

def cutWeight (x : Ix → K) (i j : Ix) :=
  (∏ k ∈ (univ.erase i).erase j, (x i - x k))⁻¹

omit [Algebra (ZMod 2) K] [CharP K 2] in
lemma cut_ne (i j : Ix) (dist : ∀ k, k ≠ i → k ≠ j → x i ≠ x k) : cutWeight x i j ≠ 0 :=
  inv_ne_zero (prod_ne_zero_iff.mpr fun k hk =>
    sub_ne_zero.mpr (dist k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1))

omit [Algebra (ZMod 2) K] [CharP K 2] in
lemma cut_sym (i j : Ix) (eq : x i = x j) : cutWeight x j i = cutWeight x i j := by
  unfold cutWeight
  rw [erase_right_comm,eq]

omit [CharP K 2] in
lemma joined (ind : AlgebraicIndependent (ZMod 2) u)
    (h : ∀ i, Spec u v (x i) (y i)) (i j : Ix) (ne : i ≠ j)
    (dist : ∀ k, k ≠ i → k ≠ j → y i ≠ y k) (δ : K) (gap : x i - x j = δ) (nz : δ ≠ 0) :
    Spec u v (δ * lagrangeWeight x i) (cutWeight y i j) := by
  have e : δ * lagrangeWeight x i = cutWeight x i j := by
    rw [lagrangeWeight,← mul_prod_erase _ _ (show j ∈ univ.erase i from mem_erase.mpr
      ⟨ne.symm,mem_univ _⟩),gap,mul_inv,← mul_assoc,mul_inv_cancel₀ nz,one_mul]
    rfl
  rw [e]
  exact (Spec.prod ((univ.erase i).erase j) (fun k _ => (h i).sub (h k))).inv ind
    (prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr
      (dist k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1))


structure Pairs (q : ℕ) where
  L : Fin q → Ix
  R : Fin q → Ix
  hl : Function.Injective L
  hr : Function.Injective R
  sep : ∀ i j, L i ≠ R j

namespace Pairs
variable {q : ℕ} (P : Pairs q)
open scoped Classical in
def core (i : Ix) := if h : ∃ e, P.R e = i then P.L h.choose else i

lemma left (e : Fin q) : P.core (P.L e) = P.L e := by
  rw [core,dif_neg]
  exact fun ⟨j,h⟩ => P.sep e j h.symm

lemma right (e : Fin q) : P.core (P.R e) = P.L e := by
  have h : ∃ j, P.R j = P.R e := ⟨e,rfl⟩
  rw [core,dif_pos h,P.hr h.choose_spec]

lemma avoid (i : Ix) (e : Fin q) : P.core i ≠ P.R e := by
  unfold core
  split
  · exact P.sep _ _
  · next h => exact fun eq => h ⟨e,eq.symm⟩

def endPt (u : Ix → K) (i : Ix) := u (P.core i)
def start (u : Ix → K) (e : Fin q) (i : Ix) :=
  if P.core i = i then P.endPt u i else P.endPt u i + u (P.R e)
def param (u : Ix → K) (e : Fin q) (i : Ix) := if i = P.R e then 0 else u i

omit [Algebra (ZMod 2) K] [CharP K 2] [Field K] in
lemma shape (hu : Function.Injective u) :
    (∀ e i, P.endPt u i = u (P.L e) ↔ i = P.L e ∨ i = P.R e) ∧
    ∀ i j, (∀ e, P.endPt u i ≠ u (P.L e)) → P.endPt u i = P.endPt u j → i = j := by
  simp only [endPt,hu.eq_iff]
  constructor
  · intro e i
    constructor
    · intro h
      unfold core at h
      split at h
      · next he =>
        exact .inr (by rw [← P.hl h]; exact he.choose_spec.symm)
      · exact .inl h
    · rintro (rfl|rfl)
      · exact P.left _
      · exact P.right _
  · intro i j hi h
    have fi (k : Ix) (hk : ∀ e, P.core k ≠ P.L e) : P.core k = k := by
      unfold core at *
      split <;> grind
    have ht : ∀ e, P.core i ≠ P.L e := fun e z => hi e (congrArg u z)
    exact (fi i ht).symm.trans (h.trans (fi j (by rw [← h]; exact ht)))

omit [CharP K 2] in
lemma motion (e : Fin q) (i : Ix) :
    Spec u (P.param u e) (P.start u e i) (P.endPt u i) := by
  have f : Spec u (P.param u e) (P.endPt u i) (P.endPt u i) := by
    simpa only [endPt,param,if_neg (P.avoid i e)] using
      (Spec.node (u:=u) (v:=P.param u e) (P.core i))
  unfold start
  split
  · exact f
  · have z : Spec u (P.param u e) (u (P.R e)) 0 := by
      simpa [param] using (Spec.node (u:=u) (v:=P.param u e) (P.R e))
    simpa only [add_zero] using f.add z

omit [CharP K 2] in
lemma nz (ind : AlgebraicIndependent (ZMod 2) u) (i : Ix) : u i ≠ 0 :=
  (Spec.node (u:=u) (v:=fun _ => 1) i).ne ind one_ne_zero

omit [Algebra (ZMod 2) K] in
lemma gap (u : Ix → K) (e j : Fin q) :
    P.start u e (P.L j) - P.start u e (P.R j) = u (P.R e) := by
  simp [start,endPt,P.left,P.right,P.sep,CharTwo.sub_eq_add,← add_assoc,CharTwo.add_self_eq_zero]

lemma injective (ind : AlgebraicIndependent (ZMod 2) u) (e : Fin q) :
    Function.Injective (P.start u e) := by
  intro i j eq
  have same : P.endPt u i = P.endPt u j := by
    by_contra h
    exact ((P.motion e i).sub (P.motion e j)).ne ind (sub_ne_zero.mpr h) (sub_eq_zero.mpr eq)
  obtain ⟨a,other⟩ := P.shape ind.injective
  by_cases ex : ∃ l, P.endPt u i = u (P.L l)
  · obtain ⟨l,hl⟩ := ex
    have hai := (a l i).mp hl
    have haj := (a l j).mp (same.symm.trans hl)
    have dis : P.start u e (P.L l) ≠ P.start u e (P.R l) :=
      sub_ne_zero.mp (by rw [P.gap]; exact nz ind _)
    grind
  exact other i j (not_exists.mp ex) same

def weights (u : Ix → K) (i : Ix) :=
  ∑ j, if i = P.L j ∨ i = P.R j then cutWeight (P.endPt u) (P.L j) (P.R j) else 0

lemma scaled_weights (ind : AlgebraicIndependent (ZMod 2) u) (e : Fin q) (i : Ix) :
    Spec u (P.param u e) (u (P.R e) * lagrangeWeight (P.start u e) i) (P.weights u i) := by
  obtain ⟨a,other⟩ := P.shape ind.injective
  have n := nz ind (P.R e)
  unfold weights
  by_cases ex : ∃ l, P.endPt u i = u (P.L l)
  · obtain ⟨l,hl⟩ := ex
    rw [sum_eq_single_of_mem l (mem_univ _),if_pos ((a l i).mp hl)]
    · rcases (a l i).mp hl with rfl|rfl
      · apply joined ind (P.motion e) _ _ (P.sep l l) _ _ (P.gap u e l) n
        intro k ha hb
        rw [hl,ne_comm]
        exact mt (a l k).mp (not_or.mpr ⟨ha,hb⟩)
      · rw [← cut_sym (P.L l) (P.R l) (show P.endPt u (P.L l) = P.endPt u (P.R l) by
          simp [endPt,P.left,P.right])]
        have rev : P.start u e (P.R l) - P.start u e (P.L l) = u (P.R e) := by
          rw [CharTwo.sub_eq_add,add_comm,← CharTwo.sub_eq_add,P.gap]
        apply joined ind (P.motion e) _ _ (P.sep l l).symm _ _ rev n
        intro k hb ha
        rw [hl,ne_comm]
        exact mt (a l k).mp (not_or.mpr ⟨ha,hb⟩)
    · intro k _ ne
      exact if_neg (fun z => ne (P.hl (ind.injective (((a k i).mpr z).symm.trans hl))))
  rw [sum_eq_zero (fun j _ => if_neg (mt (a j i).mpr (not_exists.mp ex j)))]
  have f := weight_spec ind (P.motion e) i (fun j ne eq =>
    ne (other i j (not_exists.mp ex) eq).symm)
  have z : Spec u (P.param u e) (u (P.R e)) 0 := by
    simpa [param] using (Spec.node (u:=u) (v:=P.param u e) (P.R e))
  simpa only [zero_mul] using z.mul f

#print axioms scaled_weights
end Pairs
end
end Harborth.EvenStage.Nine.Limit
