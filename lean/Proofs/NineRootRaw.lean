import NineLocalDefs
import EightAgreementKernel

namespace Harborth.EvenStage.Nine
open Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [CharP K 2] {u : Ix → K} {q δ : ℕ} {Q : Fin q → K}
set_option maxHeartbeats 1400000

omit [CharP K 2] in
lemma weight_sum (hu : Function.Injective u) (Q : Fin q → K) (r : Fin 2) (y : K)
    (cap : δ+(q-1)+2 ≤ 7) :
    ∑ i, lagrangeWeight u i * u i ^ (δ+r.val) * (u i + y) *
      (∑ e, Q e * u i ^ e.val) = 0 := by
  have vanish (k : ℕ) (hk : k ≤ 7) : ∑ i, lagrangeWeight u i * u i ^ k = 0 := by
    simpa only [lagWt_eq_lagrangeWeight] using lagWt_sum_pow_zero hu (k:=k)
      (by simp [Ix]; omega)
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro e _
  calc
    _ = (∑ i, lagrangeWeight u i * u i ^ (δ+r.val+e.val+1)) * Q e +
         (∑ i, lagrangeWeight u i * u i ^ (δ+r.val+e.val)) * (Q e * y) := by
      simp only [sum_mul,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by simp only [pow_add,pow_one]; ring
    _ = 0 := by rw [vanish _ (by omega),vanish _ (by omega)]; ring

def residual (M : Mask) (a b : Ix → Bool) : Mask := fun i j => M i j ^^ (a i ^^ b j)

lemma raw_residual (hu : Function.Injective u) (M : Mask) (a b : Ix → Bool)
    (Q : Fin q → K) (r : Fin 2) (cap : δ+(q-1)+2 ≤ 7) :
    ∃ x y : K, ∀ j, raw u (residual M a b) δ Q r j = raw u M δ Q r j + (x + u j*y) := by
  let w (i : Ix) := lagrangeWeight u i * u i ^ (δ+r.val) * (∑ e, Q e * u i ^ e.val)
  refine ⟨∑ i, w i * u i * (a i).toNat,∑ i, w i * (a i).toNat,fun j => ?_⟩
  conv_rhs =>
    rw [← add_zero (_ + _),← zero_mul ((b j).toNat : K),← weight_sum hu Q r (u j) cap]
  simp only [raw,residual,Eight.xor_nat,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold w
  simp only [mul_sum,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring

lemma kernel_residual (hu : Function.Injective u) (M : Mask) (a b : Ix → Bool)
    {O : Finset Ix} (h : Kernel u M O δ Q) (cap : δ+(q-1)+2 ≤ 7) :
    Kernel u (residual M a b) O δ Q := by
  intro r
  obtain ⟨x,y,e⟩ := raw_residual hu M a b Q r cap
  obtain ⟨s,t,f⟩ := h r
  exact ⟨s+x,t+y,fun j hj => by rw [e,f j hj]; ring⟩

def entry (u : Ix → K) (δ : ℕ) (Q : Fin q → K) (i : Ix) :=
  lagrangeWeight u i * u i^δ * (∑ e, Q e * u i ^ e.val)

lemma isolate_raw (u : Ix → K) (M : Mask) (δ : ℕ) (Q : Fin q → K) (i k j : Ix)
    (off : ∀ l, l ≠ j → l ≠ i → l ≠ k → M l j = false) :
    raw u M δ Q 1 j - u k * raw u M δ Q 0 j =
      (entry u δ Q i * (u i - u k)) * (u i + u j) * (M i j).toNat := by
  unfold raw
  rw [mul_sum,← sum_sub_distrib,sum_eq_single i]
  · simp only [entry,Fin.val_one,Fin.val_zero,pow_add,pow_one,pow_zero]
    ring
  · intro l _ ne
    by_cases lj : l = j
    · subst l; simp [CharTwo.add_self_eq_zero]
    by_cases lk : l = k
    · subst l; simp only [Fin.val_one,Fin.val_zero,pow_add,pow_one,pow_zero]; ring
    simp [off l lj ne lk]
  · simp

#print axioms isolate_raw
end
end Harborth.EvenStage.Nine
