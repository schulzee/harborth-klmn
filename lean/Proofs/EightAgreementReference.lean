import EightAgreementCollect
import EightAcross
namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {m n : ℕ}
set_option maxHeartbeats 2400000

variable [CharP K 2] [Algebra (ZMod 2) K] [Infinite K] {I : Type} [Fintype I]
  {u : Ix → K} (ind : AlgebraicIndependent (ZMod 2) u)
  (F : Subfield K) (hu : ∀ i, u i ∈ F)
  (s : I → K) (hs : AlgebraicIndependent F s)
  (B : I → Mask) (P : Fin n → Fin 2 → K)

include ind hu hs in
theorem reference (zero : ∀ M, A u M = 0 → Gauge M ∅ ∅)
    (hp : P ≠ 0) (hn : n ≤ 3)
    (ker : ∀ a, A u (B a) (atY P (s a)) = 0) :
    Covered u B (fun a => atY P (s a)) := by
  let Q := fun a => atY P (s a)
  let T := fun a => A u (B a)
  have all (a) : Kernel u (B a) ∅ (Q a) := (A_zero ind.injective _ _).mp (ker a)
  let S := univ.filter fun a => T a ≠ 0 ∧ Q a ≠ 0
  have good (a) (ha : a ∉ S) : On u (B a) (Q a) ∅ := by
    by_cases e : T a = 0
    · exact on_gauge (zero _ e)
    exact on_zero (by by_contra h; exact ha (mem_filter.mpr ⟨mem_univ _,e,h⟩))
  by_cases small : S.card ≤ 5
  · exact collect ind B Q S (by simp) (by simpa) (fun a _ => all a) good
  have nz (a) (ha : a ∈ S) : T a ≠ 0 ∧ Q a ≠ 0 := (mem_filter.mp ha).2
  have sep (a) (ha : a ∈ S) (b) (hb : b ∈ S)
      (e : LinearMap.ker (T a) ≠ LinearMap.ker (T b)) (v : Fin 2 → K)
      (av : T a v = 0) (bv : T b v = 0) : v = 0 := by
    by_contra ne
    exact e (line_eq (ker_le_one (nz a ha).1) (ker_le_one (nz b hb).1) ne av bv)
  obtain ⟨a,ha,size⟩ := heavy F s hs T (fun b => A_mem F hu (B b)) P hp S (by omega)
    (fun b _ => ker b) (fun b => LinearMap.ker (T b)) sep
  have h (b : I) : T a (Q b) = 0 := by
    funext j
    have ex (c : I) : T a (Q c) j = ∑ i, s c ^ i.val * T a (P i) j := by
      simp only [Q,atY,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [ex]
    refine atY_zero hs.injective size (fun i => T a (P i) j) ?_ b
    intro c hc
    have z : Q c ∈ LinearMap.ker (T a) := by
      rw [(mem_filter.mp hc).2]
      exact ker c
    exact (ex c).symm.trans (congrFun (LinearMap.mem_ker.mp z) j)
  apply stack ind B Q S all good (nz a ha).2
  intro b hb
  have e : LinearMap.ker (T a) = LinearMap.ker (T b) :=
    line_eq (ker_le_one (nz a ha).1) (ker_le_one (nz b hb).1) (nz b hb).2 (h b) (ker b)
  apply (A_zero ind.injective _ _).mp
  change Q a ∈ LinearMap.ker (T b)
  rw [← e]
  exact ker a
end
end Harborth.EvenStage.Eight
