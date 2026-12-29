import EightAgreementMoments
import EightAgreementKernel
import EightAgreementRank
import EightRootRaw
namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {m n : ℕ}
set_option maxHeartbeats 2400000

def diff (M N : Mask) : Mask := fun i j => M i j ^^ N i j
lemma A_diff [CharP K 2] (u : Ix → K) (M N : Mask) :
    A u (diff M N) = A u M - A u N := by
  apply LinearMap.ext
  intro Q
  funext t
  have dx (j) : raw u (diff M N) Q j = raw u M Q j + raw u N Q j := raw_xor u M N Q j
  simp only [A_apply,dx,LinearMap.sub_apply,Pi.sub_apply,mul_add,
    sum_add_distrib,CharTwo.sub_eq_add]

lemma mass_test {u : Ix → K} (hu : Function.Injective u) (M : Mask) (Q : Fin 2 → K) (j : Ix) :
    Kernel u M {j} Q ↔ ∀ t : Fin 6, A u M Q t = A u M Q 0 * u j^t.val := by
  let w := raw u M Q
  have e (c : K) (t : Fin 6) :
      coord u (fun i => w i - if i = j then c else 0) t =
        A u M Q t - lagrangeWeight u j * u j ^ t.val * c := by
    simp [coord,w,mul_sub,mul_ite,sum_sub_distrib,A_apply]
  constructor
  · rintro ⟨a,b,h⟩
    let c := w j - (a + u j*b)
    have z : coord u (fun i => w i - if i=j then c else 0) = 0 := by
      apply (coord_zero hu _).mpr
      refine ⟨a,b,?_⟩
      intro i
      by_cases ne : i=j
      · subst i; simp [c]
      simp [ne,w,h i (by simp [ne])]
    have r (t) := sub_eq_zero.mp ((e c t).symm.trans (congrFun z t))
    intro t
    rw [r t,r 0,Fin.val_zero,pow_zero]
    ring
  intro h
  let c := A u M Q 0 / lagrangeWeight u j
  have z : coord u (fun i => w i - if i=j then c else 0) = 0 := by
    funext t
    rw [e,h t]
    have := lagrangeWeight_ne_zero hu j
    dsimp [c]
    field_simp
    ring
  obtain ⟨a,b,h⟩ := (coord_zero hu _).mp z
  exact ⟨a,b,fun i ne => by simpa [w,show i ≠ j by simpa using ne] using h i⟩

lemma atY_zero {I : Type} {s : I → K} (hs : Function.Injective s)
    {S : Finset I} (sz : n ≤ S.card) (f : Fin n → K)
    (h : ∀ a ∈ S, ∑ i, s a ^ i.val * f i = 0) : ∀ a, ∑ i, s a ^ i.val * f i = 0 := by
  let P : Polynomial K := ∑ i, Polynomial.X ^ i.val * Polynomial.C (f i)
  have ep (a) : P.eval (s a) = ∑ i, s a ^ i.val * f i := by
    simp [P,Polynomial.eval_finsetSum]
    exact sum_congr rfl fun i _ => mul_comm _ _
  by_cases z : n = 0
  · subst n; simp
  have deg : P.natDegree ≤ n-1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (Polynomial.natDegree_mul_C_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)
  have eq := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    (hs.comp (Subtype.val_injective (p:=fun i => i ∈ S))) (fun a => (ep _).trans (h a a.property))
    (by simp; omega)
  intro a; rw [← ep,eq,Polynomial.eval_zero]
end
end Harborth.EvenStage.Eight
