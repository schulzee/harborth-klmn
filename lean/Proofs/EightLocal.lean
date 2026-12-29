import EightLocalWeights
import EightCollision
import EightMatch
import EightRoot

/-! K567 §8, local arrays on eight nodes. The same argument treats scalar
and stacked masks, with zero or one omitted target. -/
namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Finset
noncomputable section
variable {K ι : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {u : Ix → K} {O : Finset Ix} {M : ι → Mask}
set_option maxHeartbeats 2400000

namespace Limit.Pairs
variable (P : Pairs)

private lemma retained (ho : O.card ≤ 1) (a b : Ix) (ne : a ≠ b) :
    ∃ i : Target O, i.val = a ∨ i.val = b := by
  by_cases h : a ∈ O
  · have hb : b ∉ O := fun g => ne ((card_le_one.mp ho) a h b g)
    exact ⟨⟨b,hb⟩,.inr rfl⟩
  exact ⟨⟨a,h⟩,.inl rfl⟩

omit [Algebra (ZMod 2) K] in
private lemma bit_sum (p q : Bool) :
    ((p ^^ q).toNat : K) = p.toNat + (q.toNat : K) := by
  cases p <;> cases q <;> simp [CharTwo.add_self_eq_zero]

def coeff (u : Ix → K) (s t : K) (i j : Ix) :=
  cutWeight (P.endPt u) i j * u i ^ 2 * (s + u i * t)

omit [Algebra (ZMod 2) K] in
lemma out_eq (hu : Function.Injective u) (s t : K) (N : Mask) (j : Ix) :
    s * out (P.endPt u) (P.weights u) N 0 j + t * out (P.endPt u) (P.weights u) N 1 j =
    P.coeff u s t P.a P.b * (u P.a+P.endPt u j) * (N P.a j ^^ N P.b j).toNat +
    P.coeff u s t P.c P.d * (u P.c+P.endPt u j) * (N P.c j ^^ N P.d j).toNat := by
  obtain ⟨a,c,_⟩ := P.shape hu
  let W (i : Ix) := P.weights u i * P.endPt u i ^ 2 * (P.endPt u i+P.endPt u j) *
    (s+P.endPt u i*t) * (N i j).toNat
  trans ∑ i ∈ ({P.a,P.b,P.c,P.d} : Finset Ix), W i
  · trans ∑ i, W i
    · simp only [out,mul_sum,← sum_add_distrib,pow_zero,pow_one]
      exact sum_congr rfl fun i _ => by unfold W; ring
    symm
    refine sum_subset (subset_univ _) (fun i _ ne => ?_)
    simp only [mem_insert,mem_singleton,not_or] at ne
    simp [W,weights,ne.1,ne.2.1,ne.2.2.1,ne.2.2.2]
  rw [bit_sum,bit_sum]
  simp [sum_insert,W,weights,coeff,P.ab,P.ac,P.ad,P.bc,P.bd,P.cd,P.ac.symm,
    P.ad.symm,P.bc.symm,P.bd.symm,(a P.a).mpr (.inl rfl),(a P.b).mpr (.inr rfl),
    (c P.c).mpr (.inl rfl),(c P.d).mpr (.inr rfl)]
  ring

omit [CharP K 2] in
lemma active (ind : AlgebraicIndependent (ZMod 2) u) (s t : K) (nz : s ≠ 0 ∨ t ≠ 0) :
    P.coeff u s t P.a P.b ≠ 0 ∨ P.coeff u s t P.c P.d ≠ 0 := by
  obtain ⟨a,c,_⟩ := P.shape ind.injective
  have ab : cutWeight (P.endPt u) P.a P.b ≠ 0 := by
    apply cut_ne
    intro k ka kb
    rw [(a P.a).mpr (.inl rfl),ne_comm]
    exact mt (a k).mp (not_or.mpr ⟨ka,kb⟩)
  have cd : cutWeight (P.endPt u) P.c P.d ≠ 0 := by
    apply cut_ne
    intro k kc kd
    rw [(c P.c).mpr (.inl rfl),ne_comm]
    exact mt (c k).mp (not_or.mpr ⟨kc,kd⟩)
  by_contra! h
  have za := (mul_eq_zero.mp h.1).resolve_left (mul_ne_zero ab (pow_ne_zero 2 (Pairs.nz ind _)))
  have zc := (mul_eq_zero.mp h.2).resolve_left (mul_ne_zero cd (pow_ne_zero 2 (Pairs.nz ind _)))
  have et : (u P.a-u P.c)*t = 0 := by linear_combination za - zc
  have zt := (mul_eq_zero.mp et).resolve_left (sub_ne_zero.mpr (ind.injective.ne P.ac))
  simp [zt] at za
  simp [zt,za] at nz

theorem compare_pairs (ind : AlgebraicIndependent (ZMod 2) u) (ho : O.card ≤ 1)
    (h : Minor u (lagrangeWeight u) M O)
    (e : Edge M O P.a P.b) (f : Edge M O P.c P.d) :
    ∃ j, ¬ Edge M (insert j O) P.a P.b ∧ ¬ Edge M (insert j O) P.c P.d := by
  obtain ⟨a,c,hx⟩ := P.shape ind.injective
  obtain ⟨i,hi⟩ := retained ho _ _ P.ab
  obtain ⟨j,hj⟩ := retained ho _ _ P.cd
  have ne := ind.injective.ne P.ac
  obtain ⟨s,t,nz,aff⟩ := minor_affine (P.collapse ind h) i j
    (by rw [(a _).mpr hi,(c _).mpr hj]; exact ne)
  apply Eight.singleton e f ho (P.endPt u) (u P.a) (u P.c) ne a c hx _ _ (P.active ind s t nz)
  simpa only [P.out_eq ind.injective] using aff
end Limit.Pairs

theorem local_array (u : Ix → K) (ind : AlgebraicIndependent (ZMod 2) u)
    (M : ι → Mask) (O : Finset Ix) (ho : O.card ≤ 1) (Q : Fin 2 → K)
    (ne : Q ≠ 0) (h : ∀ k, Kernel u (M k) O Q) :
    (∃ i, ∀ k, Gauge (M k) {i} O) ∨ (∃ j, ∀ k, Gauge (M k) ∅ (insert j O)) := by
  apply match_array M O ho
  intro a b c d e f ac ad bc bd
  let P : Limit.Pairs := ⟨a,b,c,d,e.1,ac,ad,bc,bd,f.1⟩
  exact P.compare_pairs ind ho (Limit.kernel_minor u M Q ne h) e f

theorem local_root (u : Ix → K) (ind : AlgebraicIndependent (ZMod 2) u)
    (M : ι → Mask) (O : Finset Ix) (ho : O.card ≤ 1) (Q : Fin 2 → K)
    (ne : Q ≠ 0) (h : ∀ k, Kernel u (M k) O Q) :
    (∃ i, Q 0 + u i * Q 1 = 0 ∧ ∀ k, Gauge (M k) {i} O) ∨
      (∃ j, ∀ k, Gauge (M k) ∅ (insert j O)) := by
  rcases local_array u ind M O ho Q ne h with ⟨i,g⟩|e
  · by_cases ev : Q 0 + u i * Q 1 = 0
    · exact .inl ⟨i,ev,g⟩
    refine .inr ⟨i,fun k => ?_⟩
    obtain ⟨a,b,hg⟩ := (kernel_root u ind (M k) O ho Q (h k) i (g k)).resolve_left ev
    exact ⟨a,b,fun r t rt hr ht => hg r t rt hr (fun e => ht (mem_insert_of_mem e))⟩
  exact .inr e

#print axioms local_array
#print axioms local_root
end
end Harborth.EvenStage.Eight
