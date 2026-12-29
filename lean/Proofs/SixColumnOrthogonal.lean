import SixColumnDivision
import EvenScalarDeriv
/-! Moment duality on one axis and its tensor square. -/
namespace Harborth.SixColumn
open Harborth.Paper1 Polynomial
noncomputable section
variable {K : Type} [Field K] {n d : ℕ} {u : Fin n → K}

abbrev wt (u : Fin n → K) := lagrangeWeight u

lemma wtMoment (hu : Function.Injective u) (p : ℕ) (hp : p < n) :
    (∑ i, wt u i * u i ^ p) = if p+1 = n then 1 else 0 := by
  split
  · have e := coeff_top_eq_sum_lagrange hu (by omega) (P := X ^ p)
      (by rw [natDegree_X_pow]; omega)
    simpa [wt,coeff_X_pow,show n-1=p by omega] using e.symm
  · simpa [wt] using sum_lagrange_eq_zero hu (by omega) (P := X ^ p)
      (by rw [natDegree_X_pow]; omega)

def Bound (u : Fin n → K) (v : Fin n → K) (d : ℕ) : Prop :=
  ∀ k, k+d < n → M u (wt u) v k = 0

lemma dual (hu : Function.Injective u) (v w : Fin n → K) (d : ℕ)
    (h : Bound u v d) (hw : ∀ p < d, M u (wt u) w p = 0) :
    (∑ i, wt u i * v i * w i) = 0 := by
  induction d generalizing v with
  | zero =>
    have e := M_inj hu (lagrangeWeight_ne_zero hu) (v := v) (fun k hk => h k (by omega))
    simp [e]
  | succ d ih =>
    by_cases big : n ≤ d
    · have e := M_inj hu (lagrangeWeight_ne_zero hu) (v := w) (fun k hk => hw k (by omega))
      simp [e]
    let c := M u (wt u) v (n-d-1)
    let V := fun i => v i - c * u i ^ d
    have hv : Bound u V d := by
      intro k hk
      have e : M u (wt u) V k = M u (wt u) v k - c * ∑ i, wt u i * u i ^ (d+k) := by
        simp only [M,V,pow_add,Finset.mul_sum,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e,wtMoment hu _ (by omega)]
      split
      · rw [show k=n-d-1 by omega,mul_one]; exact sub_self _
      · rw [h k (by omega),mul_zero,sub_zero]
    have e : (∑ i, wt u i * v i * w i) =
        (∑ i, wt u i * V i * w i) + c * M u (wt u) w d := by
      simp only [M,V,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e,ih V hv (fun p hp => hw p (by omega)),hw d (by omega),mul_zero,add_zero]

def Box (u : Fin n → K) (G : Sq n K) (d : ℕ) : Prop :=
  (∀ i, Bound u (G i) d) ∧ (∀ j, Bound u (fun i => G i j) d)

lemma dual2 (hu : Function.Injective u) {G T : Sq n K} (h : Box u G d)
    (ht : ∀ p q, p < d → q < d → MM u (wt u) T p q = 0) :
    (∑ i, wt u i * ∑ j, wt u j * G i j * T i j) = 0 := by
  let w := fun j p => ∑ i, wt u i * T i j * u i ^ p
  have z (p) (hp : p < d) (i) : (∑ j, wt u j * G i j * w j p) = 0 := by
    apply dual hu _ _ _ (h.1 i)
    intro q hq
    exact (MM_flip u (wt u) T q p).trans (ht p q hp hq)
  -- For a fixed i, test the function x ↦ ∑_j b_j G(i,j) T(x,j).
  -- Expand G in its first slot by the same elimination as in dual.
  let V := fun i k => ∑ j, wt u j * G i j * T k j
  have right (i p) (hp : p < d) : M u (wt u) (V i) p = 0 := by
    rw [← z p hp i]
    simp only [M,V,w,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have left (k) : Bound u (fun i => V i k) d := by
    intro p hp
    simp only [M,V,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    convert congrArg (fun x => wt u j * x * T k j) (h.2 j p hp) using 1
    · simp only [M,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp
  have trace (A : Sq n K) (m : ℕ) (hl : ∀ k, Bound u (fun i => A i k) m)
      (hr : ∀ i p, p < m → M u (wt u) (A i) p = 0) :
      (∑ i, wt u i * A i i) = 0 := by
    induction m generalizing A with
    | zero =>
      have e (i k) := M_inj hu (lagrangeWeight_ne_zero hu)
        (v := fun i => A i k) (fun p hp => hl k p (by omega)) i
      simp [e]
    | succ m ih =>
      by_cases big : n ≤ m
      · have e (i) := M_inj hu (lagrangeWeight_ne_zero hu)
          (v := A i) (fun p hp => hr i p (by omega))
        simp [e]
      let c := fun k => M u (wt u) (fun i => A i k) (n-m-1)
      let B := fun i k => A i k - c k * u i ^ m
      have hc (p) (hp : p ≤ m) : M u (wt u) c p = 0 := by
        change MM u (wt u) (Function.swap A) p (n-m-1) = 0
        rw [MM_flip]; simp only [MM,fun i => hr i p (by omega)]; simp [M]
      have hl' (k) : Bound u (fun i => B i k) m := by
        intro p hp
        have e : M u (wt u) (fun i => B i k) p =
            M u (wt u) (fun i => A i k) p - c k * ∑ i, wt u i * u i ^ (m+p) := by
          simp only [M,B,pow_add,Finset.mul_sum,← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [e,wtMoment hu _ (by omega)]
        split
        · rw [show p=n-m-1 by omega,mul_one]; exact sub_self _
        · rw [hl k p (by omega),mul_zero,sub_zero]
      have hr' (i p) (hp : p < m) : M u (wt u) (B i) p = 0 := by
        have e : M u (wt u) (B i) p = M u (wt u) (A i) p - M u (wt u) c p * u i ^ m := by
          simp only [M,B,Finset.sum_mul,← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [e,hr i p (by omega),hc p hp.le,zero_mul,sub_zero]
      have e : (∑ i, wt u i * A i i) = (∑ i, wt u i * B i i) + M u (wt u) c m := by
        simp only [M,B,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e,ih B hl' hr',hc m le_rfl,add_zero]
  exact trace V d left right
end
end Harborth.SixColumn
