import FourColumnDescentExchange
import FourColumnDescentDivide
import ParallelSmallOddLocal
namespace Harborth.FourColumn
open Harborth.ParallelSmallOdd Harborth.BasePaper.Spoke.NoPole Harborth.EvenStage Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] {a n : ℕ} {u : Fin 4 → K} {s : Fin n → K}
  {J : Tensor K a 2} {R : Pairing K n 4}

def axis (s : Fin n → K) (u : Fin 4 → K) (R : Pairing K n 4)
    (J : Tensor K a 2) (e h : ℕ) (i : Fin 4) :=
  ∑ r, ∑ t, lagrangeWeight s r * lagrangeWeight s t * atGrid s u J r i t i *
    s r ^ e * s t ^ h * R r i t i

def Diagonal (s : Fin n → K) (J : Tensor K a 2) :=
  ∀ i j r, ev _ (s r) (s r) (J i j) = 0

def Orders (R : Pairing K n 4) :=
  ∀ i, ∃ o : Equiv.Perm (Fin n), ∀ r t, r ≠ t →
    R (o r) i (o t) i = if r < t then 1 else 0

lemma row_diag (d : Diagonal s J) (x y : K) (r) :
    ev _ (s r) (s r) (sample J x y) = 0 := by
  simp only [sample,map_sum,map_smul,d _ _ _,smul_zero,Finset.sum_const_zero]

lemma collapse (d : Diagonal s J) (c : Cross s u R J) (p q e h : ℕ) :
    pair R (table s u J p q e h) =
    ∑ i, (lagrangeWeight u i ^ 2 * axis s u R J e h i) * u i ^ (p+q) := by
  simp only [pair,LinearMap.coe_mk,AddHom.coe_mk]
  have z (r i t) : (∑ j, R r i t j * table s u J p q e h r i t j) =
      R r i t i * table s u J p q e h r i t i := by
    apply Finset.sum_eq_single i
    · intro j _ ji
      by_cases rt : r=t
      · subst t; simp [table,atGrid,row_diag d]
      by_cases b : R r i t j = 0
      · simp [b]
      simp [table,c _ _ _ _ rt (Ne.symm ji) b]
    · simp
  simp only [z]
  simp only [axis,Finset.mul_sum,Finset.sum_mul,table,mon,pow_add]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

lemma separate (hu : Function.Injective u) (d : Diagonal s J) (c : Cross s u R J) (e h : ℕ)
    (z : ∀ p q, p ≤ 2 → q ≤ 1 → pair R (table s u J p q e h) = 0) :
    ∀ i, axis s u R J e h i = 0 := by
  have eq : (fun i => lagrangeWeight u i ^ 2 * axis s u R J e h i) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hu
    intro m
    have t := z (m.val - 1) (min 1 m.val) (by omega) (by omega)
    rw [collapse d c,show m.val - 1 + min 1 m.val = m.val by omega] at t
    exact t
  intro i
  exact (mul_eq_zero.mp (congrFun eq i)).resolve_left (pow_ne_zero _ (lagrangeWeight_ne_zero hu i))

lemma detector [CharP K 2] (ha : 0 < a) (hn : n=2*a+1) (hs : Function.Injective s)
    (ord : Orders R) (d : Diagonal s J) (i : Fin 4)
    (z : ∀ e h, e < a → h < a → axis s u R J e h i = 0) :
    sample J (u i) (u i) = 0 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨o,ho⟩ := ord i
  have len : 2*a+3 = n := by omega
  let f := (finCongr len).trans o
  apply detect_order hs _ (row_diag d _ _) (fun r t => R r i t i) f
  · intro r t rt
    simp only [f,Equiv.trans_apply]
    rw [ho _ _ ((finCongr len).injective.ne rt)]
    rfl
  intro e h
  simpa only [axis,atGrid,Harborth.BasePaper.Pencil.den,lagrangeWeight,CharTwo.sub_eq_add]
    using z e.val h.val e.isLt h.isLt
end
end Harborth.FourColumn
