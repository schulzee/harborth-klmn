import BaseConcrete

/-! Projective model of §3.1. Work with the exact genericity conditions
needed for interpolation, so the same proofs apply after specialization. -/
namespace Harborth.BasePaper.Pencil
open Harborth.Paper1 Polynomial
noncomputable section

variable {K : Type} [Field K] {l m n : ℕ}
structure Nodes (K : Type) [Field K] (l m n : ℕ) where
  s : Fin l → K
  t : Fin m → K
  w : Fin n → K
  hs : Function.Injective s
  ht : Function.Injective t
  hw : Function.Injective w
  ns : ∀ i, s i ≠ 0
  nt : ∀ j, t j ≠ 0
  nw : ∀ k, w k ≠ 0
  triple : ∀ i j k, s i ≠ w k * t j

variable (L : Nodes K l m n)

def nodeA (i : Fin l) := Sum.elim L.t (fun k => L.s i / L.w k)
def nodeB (j : Fin m) := Sum.elim L.s (fun k => L.w k * L.t j)
def nodeC (k : Fin n) := Sum.elim (fun i => L.s i / L.w k) L.t

lemma mixed (i j k) : L.s i / L.w k ≠ L.t j := by
  intro e
  exact L.triple i j k ((div_eq_iff (L.nw k)).mp e |>.trans (mul_comm _ _))

lemma injA (i) : Function.Injective (nodeA L i) := by
  rintro (j|k) (r|s) h
  · exact congrArg Sum.inl (L.ht h)
  · exact ((mixed L i j s) h.symm).elim
  · exact ((mixed L i r k) h).elim
  · apply congrArg Sum.inr
    apply L.hw
    change L.s i / L.w k = L.s i / L.w s at h
    rw [div_eq_div_iff (L.nw k) (L.nw s)] at h
    exact (mul_left_cancel₀ (L.ns i) h).symm

lemma injB (j) : Function.Injective (nodeB L j) := by
  rintro (i|k) (r|s) h
  · exact congrArg Sum.inl (L.hs h)
  · exact ((L.triple i j s) h).elim
  · exact ((L.triple r j k) h.symm).elim
  · exact congrArg Sum.inr (L.hw (mul_right_cancel₀ (L.nt j) h))

lemma injC (k) : Function.Injective (nodeC L k) := by
  rintro (i|j) (r|s) h
  · apply congrArg Sum.inl
    apply L.hs
    change L.s i / L.w k = L.s r / L.w k at h
    rw [div_eq_div_iff (L.nw k) (L.nw k)] at h
    exact mul_right_cancel₀ (L.nw k) h
  · exact ((mixed L i s k) h).elim
  · exact ((mixed L r j k) h.symm).elim
  · exact congrArg Sum.inr (L.ht h)

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
def den (x : I → K) (i : I) := ∏ j ∈ Finset.univ.erase i, (x i + x j)
lemma den_full (x : I → K) (i : I) :
    den x i = ∏ j, if j = i then 1 else x i + x j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [if_true,one_mul]
  exact Finset.prod_congr rfl (fun j hj => (if_neg (Finset.mem_erase.mp hj).1).symm)

lemma denL (x : I → K) (y : J → K) (i) :
    den (Sum.elim x y) (.inl i) = den x i * ∏ j, (x i + y j) := by
  simp [den_full,Fintype.prod_sum_type]

lemma denR (x : I → K) (y : J → K) (j) :
    den (Sum.elim x y) (.inr j) = (∏ i, (y j + x i)) * den y j := by
  simp [den_full,Fintype.prod_sum_type]

variable [CharP K 2]

lemma den_ne {x : I → K} (h : Function.Injective x) (i) : den x i ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw [← CharTwo.sub_eq_add]
  exact sub_ne_zero.mpr (h.ne (Finset.mem_erase.mp hj).1.symm)

lemma moment (x : I → K) (h : Function.Injective x) (d : ℕ)
    (hd : d + 2 ≤ Fintype.card I) : ∑ i, (den x i)⁻¹ * x i ^ d = 0 := by
  let e := (Fintype.equivFin I).symm
  have eq (i) : (den x (e i))⁻¹ = lagrangeWeight (x ∘ e) i := by
    rw [den_full, ← e.prod_comp]
    unfold lagrangeWeight
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [e.injective.eq_iff,if_true,one_mul]
    apply Finset.prod_congr rfl
    intro j hj
    simp [CharTwo.sub_eq_add, (Finset.mem_erase.mp hj).1]
  rw [← e.sum_comp]
  simp_rw [eq]
  simpa using sum_lagrange_eq_zero (P := X^d) (h.comp e.injective) (by omega) (by simp; omega)
#print axioms moment
end
end Harborth.BasePaper.Pencil
