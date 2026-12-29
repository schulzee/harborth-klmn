import EightLocalMinor

/-! Two simultaneous collisions. First impose the same nonzero difference
on both pairs. Then send this difference to zero, after cancelling it from
the four singular weights. All other scaled weights specialize to zero. -/
namespace Harborth.EvenStage.Eight.Limit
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

structure Pairs where
  a : Ix
  b : Ix
  c : Ix
  d : Ix
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

namespace Pairs
variable (P : Pairs)
def core (i : Ix) := if i = P.b then P.a else if i = P.d then P.c else i
def endPt (u : Ix → K) (i : Ix) := u (P.core i)
def start (u : Ix → K) (i : Ix) :=
  if i = P.b ∨ i = P.d then P.endPt u i + u P.b else P.endPt u i
def param (u : Ix → K) (i : Ix) := if i = P.b then 0 else u i

omit [Algebra (ZMod 2) K] [CharP K 2] in
lemma shape (hu : Function.Injective u) :
    (∀ i, P.endPt u i = u P.a ↔ i = P.a ∨ i = P.b) ∧
    (∀ i, P.endPt u i = u P.c ↔ i = P.c ∨ i = P.d) ∧
    ∀ i j, P.endPt u i ≠ u P.a → P.endPt u i ≠ u P.c →
      P.endPt u i = P.endPt u j → i = j := by
  have := P.ab
  have := P.ac
  have := P.ad
  have := P.bc
  have := P.bd
  have := P.cd
  simp only [endPt,hu.eq_iff,core]
  grind

omit [CharP K 2] in
lemma motion (i : Ix) : Spec u (P.param u) (P.start u i) (P.endPt u i) := by
  have e : P.core i ≠ P.b := by
    unfold core
    split_ifs <;> first | exact P.ab | exact P.bc.symm | assumption
  have f : Spec u (P.param u) (P.endPt u i) (P.endPt u i) := by
    simpa only [endPt,param,if_neg e] using
      (Spec.node (u:=u) (v:=P.param u) (P.core i))
  unfold start
  split
  · have z : Spec u (P.param u) (u P.b) 0 := by
      simpa [param] using (Spec.node (u:=u) (v:=P.param u) P.b)
    simpa only [add_zero] using f.add z
  exact f

omit [CharP K 2] in
lemma nz (ind : AlgebraicIndependent (ZMod 2) u) (i : Ix) : u i ≠ 0 :=
  (Spec.node (u:=u) (v:=fun _ => 1) i).ne ind one_ne_zero

omit [Algebra (ZMod 2) K] in
lemma gaps (u : Ix → K) :
    P.start u P.a - P.start u P.b = u P.b ∧ P.start u P.c - P.start u P.d = u P.b := by
  simp [start,endPt,core,P.ab,P.ad,P.bc.symm,P.cd,P.bd.symm,CharTwo.sub_eq_add,
    ← add_assoc,CharTwo.add_self_eq_zero]

omit [CharP K 2] in
lemma injective (ind : AlgebraicIndependent (ZMod 2) u) :
    Function.Injective (P.start u) := by
  intro i j e
  have same : P.endPt u i = P.endPt u j := by
    by_contra h
    exact ((P.motion i).sub (P.motion j)).ne ind (sub_ne_zero.mpr h) (sub_eq_zero.mpr e)
  obtain ⟨a,c,other⟩ := P.shape ind.injective
  have n := nz ind P.b
  have eab : P.start u P.a ≠ P.start u P.b := by
    simp [start,P.ab,P.ad,(a P.a).mpr (Or.inl rfl),(a P.b).mpr (Or.inr rfl),n]
  have ecd : P.start u P.c ≠ P.start u P.d := by
    simp [start,P.bc.symm,P.cd,(c P.c).mpr (Or.inl rfl),(c P.d).mpr (Or.inr rfl),n]
  by_cases aa : P.endPt u i = u P.a
  · have hai := (a i).mp aa
    have haj := (a j).mp (same.symm.trans aa)
    grind
  by_cases cc : P.endPt u i = u P.c
  · have hci := (c i).mp cc
    have hcj := (c j).mp (same.symm.trans cc)
    grind
  exact other i j aa cc same

def weights (u : Ix → K) (i : Ix) :=
  if i = P.a ∨ i = P.b then cutWeight (P.endPt u) P.a P.b
  else if i = P.c ∨ i = P.d then cutWeight (P.endPt u) P.c P.d else 0

lemma scaled_weights (ind : AlgebraicIndependent (ZMod 2) u) (i : Ix) :
    Spec u (P.param u) (u P.b * lagrangeWeight (P.start u) i) (P.weights u i) := by
  obtain ⟨a,c,other⟩ := P.shape ind.injective
  obtain ⟨ab,cd⟩ := P.gaps u
  have rev (r s : K) (h : r-s = u P.b) : s-r = u P.b := by
    rw [CharTwo.sub_eq_add,add_comm,← CharTwo.sub_eq_add,h]
  have n := nz ind P.b
  unfold weights
  split
  · next h =>
    rcases h with rfl|rfl
    · apply joined ind P.motion _ _ P.ab _ _ ab n
      intro k ha hb
      rw [(a P.a).mpr (.inl rfl),ne_comm]
      exact mt (a k).mp (not_or.mpr ⟨ha,hb⟩)
    · rw [← cut_sym P.a P.b (show P.endPt u P.a = P.endPt u P.b by grind)]
      apply joined ind P.motion _ _ P.ab.symm _ _ (rev _ _ ab) n
      intro k hb ha
      rw [(a P.b).mpr (.inr rfl),ne_comm]
      exact mt (a k).mp (not_or.mpr ⟨ha,hb⟩)
  split
  · next h =>
    rcases h with rfl|rfl
    · apply joined ind P.motion _ _ P.cd _ _ cd n
      intro k hc hd
      rw [(c P.c).mpr (.inl rfl),ne_comm]
      exact mt (c k).mp (not_or.mpr ⟨hc,hd⟩)
    · rw [← cut_sym P.c P.d (show P.endPt u P.c = P.endPt u P.d by grind)]
      apply joined ind P.motion _ _ P.cd.symm _ _ (rev _ _ cd) n
      intro k hd hc
      rw [(c P.d).mpr (.inr rfl),ne_comm]
      exact mt (c k).mp (not_or.mpr ⟨hc,hd⟩)
  next ha hc =>
    have e := weight_spec ind P.motion i (fun j ne eq =>
      ne (other i j (mt (a i).mp ha) (mt (c i).mp hc) eq).symm)
    have z : Spec u (P.param u) (u P.b) 0 := by
      simpa [param] using (Spec.node (u:=u) (v:=P.param u) P.b)
    simpa only [zero_mul] using z.mul e

theorem collapse (ind : AlgebraicIndependent (ZMod 2) u) {M : ι → Mask}
    (h : Minor u (lagrangeWeight u) M O) : Minor (P.endPt u) (P.weights u) M O := by
  have e : Minor (P.start u) (lagrangeWeight (P.start u)) M O :=
    specialize (v:=P.start u) ind Spec.node
      (fun i => weight_spec ind Spec.node i (fun _ ne => (P.injective ind).ne ne.symm)) h
  exact specialize ind P.motion (P.scaled_weights ind) (scale e (u P.b))

#print axioms collapse
end Pairs
end
end Harborth.EvenStage.Eight.Limit
