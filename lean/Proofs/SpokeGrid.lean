import SpokeGridCore
import SpokeBasis

namespace Harborth.BasePaper.Spoke
open Harborth.ResidueDouble Harborth.ParallelSmallOdd Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {d h : ℕ}

namespace GridCore
lemma dx (p : Index 1 d h) (y : K) : Deg d (fun x => g0 p x y) := by
  unfold g0
  by_cases a : p.k < h
  · exact ⟨0,by simp,by simp [a]⟩
  by_cases b : p.k = h
  · refine ⟨X ^ min p.j d * C (y ^ (p.j-d)),?_,by simp [b]⟩
    exact (natDegree_mul_C_le _ _).trans (by simp)
  have high := p.high (by omega)
  refine ⟨(X+C y) * X ^ (p.j-1),natDegree_mul_le.trans ?_,by simp [a,b]⟩
  rw [natDegree_X_add_C,natDegree_X_pow]
  omega

lemma dy (p : Index 1 d h) (x : K) : Deg 1 (fun y => g0 p x y) := by
  unfold g0
  by_cases a : p.k < h
  · exact ⟨0,by simp,by simp [a]⟩
  by_cases b : p.k = h
  · refine ⟨C (x ^ min p.j d) * X ^ (p.j-d),?_,by simp [b]⟩
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; have := p.hj; omega)
  refine ⟨(X+C x) * C (x ^ (p.j-1)),?_,by simp [a,b,add_comm]⟩
  exact (natDegree_mul_C_le _ _).trans (by simp)

variable [CharP K 2]

lemma diag (p : Index 1 d h) (x : K) :
    g0 p x x = if p.k = h then x ^ p.j else 0 := by
  by_cases b : p.k = h
  · simp [g0,b,← pow_add,show min p.j d + (p.j-d) = p.j by omega]
  simp [g0,b,CharTwo.add_self_eq_zero]

lemma recover [Infinite K] (f : Index 1 d h → K)
    (zero : ∀ x y, ∑ p, f p * g0 p x y = 0) :
    ∀ p, h ≤ p.k → f p = 0 := by
  have equal : ∀ p : Index 1 d h, p.k = h → f p = 0 := by
    apply independent (fun p => p.k = h) f Index.j
    · intro i j hi hj he
      exact Index.ext he (hi.trans hj.symm)
    · intro x
      simpa only [diag,mul_ite,ite_mul,mul_zero,zero_mul] using zero x x
  have high : ∀ p : Index 1 d h, h < p.k → f p = 0 := by
    apply independent (fun p => h < p.k) f (fun p => p.j-1)
    · intro i j hi hj e
      have := i.high hi
      have := j.high hj
      have := i.k_le
      have := j.k_le
      apply Index.ext <;> omega
    intro x
    refine Eq.trans ?_ (zero x (x+1))
    refine sum_congr rfl fun p _ => ?_
    rcases lt_trichotomy p.k h with l|e|g
    · simp [g0,l,show ¬h < p.k by omega]
    · simp [e,equal p e]
    · simp [g0,g,not_lt.mpr g.le,g.ne',← add_assoc,CharTwo.add_self_eq_zero]
  intro p hp
  exact hp.eq_or_lt.elim (fun e => equal p e.symm) (high p)
end GridCore

open GridCore
theorem grid_zero [CharP K 2] [Infinite K] (G : Grid K 3 (2*d)) (hd : 0 < d)
    (F : Index 1 d h → Index 1 d h → K) (_sym : ∀ p q, F p q = F q p)
    (lo : ∀ p q, p.k ≤ h → q.k ≤ h → F p q = 0)
    (zero : ∀ i j k, ∑ p, ∑ q, F p q * g0 p (G.t j) (G.s i) * g0 q (G.t k) (G.s i) = 0) :
    ∀ p q, h ≤ p.k → h ≤ q.k → F p q = 0 := by
  let A := fun x y u v => ∑ p, ∑ q, F p q * g0 p x y * g0 q u v
  have z : ∀ x y u v, A x y u v = 0 := by
    refine exclusion A ?_ ?_ ?_ ?_ G.s G.t G.hs G.ht hd ?_ zero
    · intro y u v
      apply Deg.sum; intro p; apply Deg.sum; intro q
      exact ((dx p y).scale (F p q * g0 q u v)).eq (fun x => by ring)
    · intro x u v
      apply Deg.sum; intro p; apply Deg.sum; intro q
      exact ((dy p x).scale (F p q * g0 q u v)).eq (fun y => by ring)
    · intro x y v
      apply Deg.sum; intro p; apply Deg.sum; intro q
      exact (dx q v).scale _
    · intro x y u
      apply Deg.sum; intro p; apply Deg.sum; intro q
      exact (dy q u).scale _
    · intro x u
      apply sum_eq_zero; intro p _; apply sum_eq_zero; intro q _
      rw [GridCore.diag,GridCore.diag]
      split_ifs with hp hq
      · rw [lo p q hp.le hq.le,zero_mul,zero_mul]
      all_goals simp
  intro p q hp hq
  apply GridCore.recover (F p) _ q hq
  intro u v
  apply GridCore.recover (fun a => ∑ b, F a b * g0 b u v) _ p hp
  intro x y
  rw [← z x y u v]
  unfold A
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => by ring

#print axioms grid_zero
end
end Harborth.BasePaper.Spoke
