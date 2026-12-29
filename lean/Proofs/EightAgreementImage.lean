import EightAgreementCollect
import EightTargetRank
namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {m n : ℕ}
set_option maxHeartbeats 2400000

variable [CharP K 2] {I : Type} {u : Ix → K}

def Comparison (u : Ix → K) : Prop :=
  ∀ M N : Mask, A u M ≠ 0 → LinearMap.range (A u M) = LinearMap.range (A u N) →
    LinearMap.ker (A u M) ≠ LinearMap.ker (A u N) →
    (∃ v ≠ 0, A u M v = 0) → ∃ j, Gauge M ∅ {j} ∧ Gauge N ∅ {j}

lemma classify (hu : Function.Injective u)
    (zero : ∀ M, A u M = 0 → Gauge M ∅ ∅) (cmp : Comparison u)
    (B : I → Mask) (S : Finset I)
    (sing : ∀ a ∈ S, ∃ v ≠ 0, A u (B a) v = 0)
    (pairs : ∀ a ∈ S, ∀ b ∈ S, ∃ v ≠ 0, A u (B a) v = A u (B b) v) :
    (∃ v : Fin 2 → K, v ≠ 0 ∧ ∀ a ∈ S, A u (B a) v = 0) ∨
    ∃ j, ∀ a ∈ S, Gauge (B a) ∅ {j} := by
  let T a := A u (B a)
  by_cases all : ∀ a ∈ S, T a = 0
  · exact .inl ⟨1,one_ne_zero,fun a ha => by change T a _ = _; rw [all a ha]; rfl⟩
  push Not at all
  obtain ⟨a,ha,na⟩ := all
  obtain ⟨v,nv,av⟩ := sing a ha
  by_cases common : ∀ b ∈ S, T b v = 0
  · exact .inl ⟨v,nv,common⟩
  right
  push Not at common
  obtain ⟨b,hb,bv⟩ := common
  have nb : T b ≠ 0 := fun z => bv (by rw [z]; rfl)
  have diff : LinearMap.ker (T a) ≠ LinearMap.ker (T b) := by
    intro e
    have h : v ∈ LinearMap.ker (T a) := av
    rw [e] at h
    exact bv h
  have pair (c) (hc : c ∈ S) (nc : T c ≠ 0) (e) (he : e ∈ S) (ne : T e ≠ 0)
      (d : LinearMap.ker (T c) ≠ LinearMap.ker (T e)) :
      ∃ j, Gauge (B c) ∅ {j} ∧ Gauge (B e) ∅ {j} :=
    cmp _ _ nc (range_eq nc ne (sing c hc) (sing e he) d (pairs c hc e he)) d (sing c hc)
  obtain ⟨j,ga,gb⟩ := pair a ha na b hb nb diff
  refine ⟨j,?_⟩
  intro c hc
  by_cases nc : T c = 0
  · obtain ⟨x,y,e⟩ := zero _ nc
    exact ⟨x,y,fun i j ij hi _ => e i j ij hi (notMem_empty _)⟩
  by_cases e : LinearMap.ker (T a) = LinearMap.ker (T c)
  · obtain ⟨k,hk,gk⟩ := pair b hb nb c hc nc (fun h => diff (e.trans h.symm))
    rw [target_unique hu nb gb hk]
    exact gk
  obtain ⟨k,hk,gk⟩ := pair a ha na c hc nc e
  rw [target_unique hu na ga hk]
  exact gk

lemma extend_mass {s : I → K} (hs : Function.Injective s)
    {S : Finset I} (sz : n ≤ S.card) (hu : Function.Injective u)
    (P : Fin n → Fin 2 → K) (B : I → Mask) (L : Fin n → Fin 6 → K)
    (eq : ∀ a, A u (B a) (atY P (s a)) = atY L (s a))
    (j : Ix) (g : ∀ a ∈ S, Gauge (B a) ∅ {j}) :
    ∀ a, Kernel u (B a) {j} (atY P (s a)) := by
  intro a
  apply (mass_test hu _ _ j).mpr
  intro t
  rw [eq]
  let f (i : Fin n) := L i t - L i 0 * u j^t.val
  have test (b) : (∑ i, s b ^ i.val * f i) =
      atY L (s b) t - atY L (s b) 0 * u j ^ t.val := by
    simp only [atY,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f,mul_sub,
      sum_sub_distrib,sum_mul,mul_assoc]
  rw [← sub_eq_zero,← test]
  refine atY_zero hs sz f ?_ a
  intro b hb
  rw [test,sub_eq_zero,← eq]
  exact (mass_test hu _ _ j).mp (gauge_kernel hu (g b hb) _) t

end
end Harborth.EvenStage.Eight
