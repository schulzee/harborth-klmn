import OddFreeDefs
import OddTwoStarDefs
import EvenStageLocalOrder

namespace Harborth.EvenStage.OddTwo.Star
open Harborth.Paper1 Harborth.EvenScalar Harborth.EvenScalar.Grid Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d m n : ℕ}

lemma clean_test {u : Fin n → K} (hu : Function.Injective u) (hd : 2 ≤ n)
    (P : K → K → K) {a b r m : ℕ} (h1 : ∀ y, Deg a (fun s => P s y)) (h2 : ∀ s, Deg b (P s))
    (hr : r+a+3 ≤ n) (ht : m+b+3 ≤ n)
    (M L : Fin n → Fin n → K) (A B : Fin n → K)
    (clean : ∀ i j, i ≠ j → M i j = L i j + A i + B j) :
    localTest u M P r m = localTest u L P r m := by
  have e : localTest u M P r m = localTest u L P r m +
      localTest u (fun i _ => A i) P r m + localTest u (fun _ j => B j) P r m := by
    simp only [localTest,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i=j
    · simp [h,tested,CharTwo.add_self_eq_zero]
    rw [clean i j h]; ring
  have x : localTest u (fun i _ => A i) P r m = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have bd : Deg (n-2) (tested P r m (u i)) :=
      (((Deg.konst _).add Deg.var).mul (h2 _) (le_refl _)).mul
        ((Deg.konst (a:=0) _).mul (Deg.power m) (le_refl _)) (by omega)
    rw [← mul_zero (lagrangeWeight u i * A i),← bd.sum hu hd,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have y : localTest u (fun _ j => B j) P r m = 0 := by
    unfold localTest
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have bd : Deg (n-2) (fun s => tested P r m s (u j)) :=
      ((Deg.var.add (Deg.konst _)).mul (h1 _) (le_refl _)).mul
        ((Deg.power r).mul (Deg.konst (a:=0) _) (le_refl _)) (by omega)
    rw [← mul_zero (lagrangeWeight u j * B j),← bd.sum hu hd,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e,x,y,add_zero,add_zero]

lemma reduce_test {x : Fin m → K} (hx : Function.Injective x) (hm : 2 ≤ m)
    (u : Fin n → K) (P : K → K → K → K) {a b k l : ℕ}
    (h1 : ∀ v y, Deg a (fun s => P s y v)) (h2 : ∀ v s, Deg b (fun y => P s y v))
    (hk : k+a+3 ≤ m) (hl : l+b+3 ≤ m)
    (M : Fin m → Fin m → Fin n → K) (T : Fin m → Fin m → K)
    (S : Finset (Fin n)) (g : ∀ i, ∃ σ θ : Fin m → K, ∀ p q, p ≠ q →
      M p q i = (if i ∈ S then T p q else 0) + σ p + θ q) (t : ℕ) :
    (∑ p, ∑ q, ∑ i, lagrangeWeight x p * lagrangeWeight x q * lagrangeWeight u i *
      M p q i * tested (fun s y => P s y (u i)) k l (x p) (x q) * u i ^ t) =
    ∑ i ∈ S, lagrangeWeight u i * u i ^ t * localTest x T (fun s y => P s y (u i)) k l := by
  conv_lhs =>
    arg 2; ext p
    rw [sum_comm]
  rw [sum_comm,← sum_filter_add_sum_filter_not univ (fun i => i ∈ S)]
  have f (i) : (∑ p, ∑ q, lagrangeWeight x p * lagrangeWeight x q * lagrangeWeight u i *
      M p q i * tested (fun s y => P s y (u i)) k l (x p) (x q) * u i ^ t) =
      lagrangeWeight u i * u i ^ t *
        localTest x (fun p q => if i ∈ S then T p q else 0) (fun s y => P s y (u i)) k l := by
    obtain ⟨σ,θ,h⟩ := g i
    rw [← clean_test hx hm _ (h1 (u i)) (h2 (u i)) hk hl (fun p q => M p q i) _ σ θ h]
    simp only [localTest,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp_rw [f]
  rw [show univ.filter (fun i => i ∈ S) = S by ext; simp]
  conv_rhs => rw [← add_zero (∑ i ∈ S, _)]
  congr 1
  · exact sum_congr rfl fun i hi => by simp [hi]
  exact sum_eq_zero fun i hi => by simp [localTest,(mem_filter.mp hi).2]
end
end Harborth.EvenStage.OddTwo.Star
