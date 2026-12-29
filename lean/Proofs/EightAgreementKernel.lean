import EightAgreementMap
import FamilyMoments
namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {m n : ℕ}
set_option maxHeartbeats 2400000

variable {u : Ix → K}
def coord (u : Ix → K) : (Ix → K) →ₗ[K] (Fin 6 → K) where
  toFun w t := ∑ j, lagrangeWeight u j * u j^t.val * w j
  map_add' f g := by funext t; simp [mul_add,sum_add_distrib]
  map_smul' c f := by
    funext t
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma mom8 (hu : Function.Injective u) (k : ℕ) (hk : k ≤ 6) :
    ∑ j, lagrangeWeight u j * u j^k = 0 := by
  simpa using sum_lagrange_eq_zero hu (by decide) (P:=Polynomial.X^k)
    (by rw [Polynomial.natDegree_X_pow]; exact hk)

lemma coord_zero (hu : Function.Injective u) (w : Ix → K) :
    coord u w = 0 ↔ ∃ a b : K, ∀ j, w j = a + u j * b := by
  constructor
  · intro e
    apply Family.Moments.affine hu w 0 1 (by decide) (by decide)
    intro k hk
    have z := congrFun e ⟨k,by omega⟩
    refine Eq.trans ?_ z
    simp only [coord,LinearMap.coe_mk,AddHom.coe_mk]
    exact sum_congr rfl fun _ _ => by ring
  rintro ⟨a,b,h⟩
  funext t
  change (∑ j, lagrangeWeight u j * u j ^ t.val * w j) = 0
  calc
    _ = (∑ j, lagrangeWeight u j * u j ^ t.val) * a +
        (∑ j, lagrangeWeight u j * u j ^ (t.val+1)) * b := by
      rw [sum_mul,sum_mul,← sum_add_distrib]
      exact sum_congr rfl fun j _ => by rw [h]; ring
    _ = 0 := by rw [mom8 hu _ (by omega),mom8 hu _ (by omega)]; ring

lemma A_zero (hu : Function.Injective u) (M : Mask) (Q : Fin 2 → K) :
    A u M Q = 0 ↔ Kernel u M ∅ Q := by
  change coord u (raw u M Q) = 0 ↔ _
  simp [Kernel,coord_zero hu]

lemma A_eq (hu : Function.Injective u) (M N : Mask) (Q R : Fin 2 → K) :
    A u M Q = A u N R ↔ ∃ a b : K, ∀ j, raw u M Q j - raw u N R j = a + u j * b := by
  change coord u (raw u M Q) = coord u (raw u N R) ↔ _
  rw [← sub_eq_zero,← map_sub,coord_zero hu]
  rfl
lemma xor_nat [CharP K 2] (a b : Bool) :
    ((a ^^ b).toNat : K) = (a.toNat : K) + b.toNat := by
  cases a <;> cases b <;> simp [CharTwo.add_self_eq_zero]

lemma gauge_kernel [CharP K 2] (hu : Function.Injective u) {M : Mask} {O : Finset Ix}
    (g : Gauge M ∅ O) (Q : Fin 2 → K) : Kernel u M O Q := by
  obtain ⟨a,b,e⟩ := g
  let f (i : Ix) := lagrangeWeight u i * u i ^ 2 * (Q 0 + u i * Q 1)
  refine ⟨∑ i, f i * u i * (a i).toNat,∑ i, f i * (a i).toNat,?_⟩
  intro j hj
  have z : ∑ i, f i * (u i + u j) = 0 := by
    calc
      _ = (∑ i, lagrangeWeight u i * u i ^ 2) * (u j * Q 0) +
          (∑ i, lagrangeWeight u i * u i ^ 3) * (Q 0 + u j * Q 1) +
          (∑ i, lagrangeWeight u i * u i ^ 4) * Q 1 := by
        simp only [sum_mul,← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by unfold f; ring
      _ = 0 := by rw [mom8 hu 2 (by decide),mom8 hu 3 (by decide),mom8 hu 4 (by decide)]; ring
  conv_rhs => rw [← add_zero (_ + _),← zero_mul ((b j).toNat : K),← z]
  simp only [raw,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i = j
  · subst i
    rw [CharTwo.add_self_eq_zero]
    ring_nf
    simp [CharTwo.two_eq_zero]
  rw [e i j h (notMem_empty _) hj,xor_nat]
  unfold f; ring
end
end Harborth.EvenStage.Eight
