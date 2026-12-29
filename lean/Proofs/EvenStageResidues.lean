import EvenStageInitialBoth
import EvenStage
/-! Positive row projection directly from the row-first support. -/
namespace Harborth.EvenStage.General
open Harborth.EvenScalar Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] {a d t L : ℕ}

structure Expansion4 (K : Type) (a d L : ℕ) [Field K] where
  n : ℕ
  p : Fin n → K
  f : Fin n → ℕ
  e : Fin n → ℕ
  g : Fin n → ℕ
  h : Fin n → ℕ
  caps : ∀ i, p i ≠ 0 →
    rowFirst L ((f i:ℤ)-d+1) ((e i:ℤ)-a+1) ((g i:ℤ)-d+1) ((h i:ℤ)-a+1)

namespace Expansion4
variable (J : Expansion4 K a d L) (V : Grid K (2*d) (2*a))

def eval (u s v y : K) := ∑ i, u ^ J.f i * EvenScalar.term (J.p i) (J.e i) (J.g i) (J.h i) s v y

def strip (p : ℕ) : EvenScalar.Tri K := fun s v y =>
  ∑ i, if J.f i = p then EvenScalar.term (J.p i) (J.e i) (J.g i) (J.h i) s v y else 0

def coeff (k : ℕ) (i : Fin J.n × Fin 2) :=
  J.p i.1 * V.μ (k+J.e i.1+1-i.2.val)

def Q (k : ℕ) : EvenScalar.Tri K := fun u y v =>
  ∑ i : Fin J.n × Fin 2, EvenScalar.term (J.coeff V k i) (J.f i.1) (J.h i.1+i.2.val) (J.g i.1) u y v

lemma hit (k : ℕ) (i : Fin J.n × Fin 2) (h : J.coeff V k i ≠ 0) :
    J.p i.1 ≠ 0 ∧ 2*a+i.2.val ≤ k+J.e i.1+2 := by
  refine ⟨left_ne_zero_of_mul h,?_⟩
  by_contra bad
  exact h (by rw [coeff,V.mu_zero (by omega),mul_zero])

lemma low (k : ℕ) (hk : k < a-1-depth L d) : J.Q V k = 0 := by
  funext u y v
  apply Finset.sum_eq_zero
  intro i _
  have van : J.coeff V k i = 0 := by
    by_contra nz
    obtain ⟨np,h⟩ := J.hit V k i nz
    have h' := (J.caps i.1 np).1
    unfold EvenStage.caps at h'
    unfold depth at hk
    omega
  rw [van,EvenScalar.term,zero_mul]

lemma bound (ha : L < a) (ht : 1 ≤ t) (high : t ≤ depth L d) :
    Expansion a d t L (J.Q V (a-1-t)) := by
  let e := (Fintype.equivFin (Fin J.n × Fin 2)).symm
  refine ⟨_,(J.coeff V (a-1-t)) ∘ e,fun i => J.f (e i).1,
    fun i => J.g (e i).1,fun i => J.h (e i).1+(e i).2.val,?_,?_⟩
  · intro i nz
    obtain ⟨np,h⟩ := J.hit V _ (e i) nz
    unfold depth at high
    have c := residue_strip (t:=(t:ℤ)) (b:=((e i).2.val:ℤ)) (by omega) (by omega)
      (by omega) (J.caps (e i).1 np)
    dsimp [Bound]
    omega
  funext u y v
  symm
  exact Fintype.sum_equiv e _ _ (fun i => rfl)

lemma project (k : ℕ) (u y v : K) :
    J.Q V k u y v = ∑ b, Paper1.lagrangeWeight V.u b * (V.u b+y) * V.u b^k *
      J.eval u (V.u b) v y := by
  simp only [Q,Fintype.sum_prod_type,Fin.sum_univ_two,coeff,Fin.val_zero,Fin.val_one,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.add_zero,EvenScalar.term,μ,eval,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma decompose (u s v y : K) :
    J.eval u s v y = ∑ f : Fin (d+L), u^f.val * J.strip f s v y := by
  simp only [eval,strip,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases z : J.p i = 0
  · simp [EvenScalar.term,z]
  have c := (J.caps i z).1
  unfold EvenStage.caps at c
  let f : Fin (d+L) := ⟨J.f i,by omega⟩
  rw [Finset.sum_eq_single_of_mem f (Finset.mem_univ _)]
  · simp [f]
  intro j _ ne
  have h : J.f i ≠ j.val := fun e => ne (Fin.ext e.symm)
  simp [h]

#print axioms Expansion4.bound
#print axioms project
end Expansion4
end
end Harborth.EvenStage.General

