import FamilyMoments

/-! Odd-center descent on the sampled table. The moment conditions express
the total degree cap. Divide the entries off the diagonal. The row and
column sums of the quotient agree by the moment recurrence. Their common
value lies in both kernels, hence vanishes. This avoids interpolation of
the auxiliary table between nodes. -/
namespace Harborth.ParallelSmallOdd
open Harborth.Paper1 Finset
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

def wt (x : Fin n → K) (r : ℕ) (i : Fin n) := lagrangeWeight x i * x i ^ r
def moment (x : Fin n → K) (P : Fin n → Fin n → V) (r s : ℕ) :=
  ∑ i, wt x r i • ∑ j, wt x s j • P i j

lemma isolate {x : Fin n → K} (hx : Function.Injective x)
    {v : Fin n → V} (h : ∀ r < n, ∑ i, wt x r i • v i = 0) : ∀ i, v i = 0 := by
  intro i
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  have z := Family.Moments.isolate hx (fun j => lagrangeWeight x j * f (v j)) ∅
    (by simp) (by
      intro r hr
      have e := congrArg f (h r (by have := i.isLt; simp at hr; omega))
      simpa only [map_sum,map_smul,smul_eq_mul,wt,map_zero,mul_assoc,mul_left_comm,mul_comm] using e) i
  exact (mul_eq_zero.mp z).resolve_left (lagrangeWeight_ne_zero hx i)

lemma step {x : Fin n → K} {P Q : Fin n → Fin n → V}
    (d : ∀ i j, P i j = (x i - x j) • Q i j) (r s) :
    moment x P r s = moment x Q (r+1) s - moment x Q r (s+1) := by
  simp only [moment,smul_sum,← sum_sub_distrib,d,smul_smul,wt,pow_succ]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← sub_smul]
  congr 1
  ring

theorem descent {x : Fin n → K} (hx : Function.Injective x)
    (R C : Fin n → Submodule K V)
    (sep : ∀ i v, v ∈ R i → v ∈ C i → v = 0)
    (P : Fin n → Fin n → V)
    (row : ∀ i j, P i j ∈ R i) (col : ∀ i j, P i j ∈ C j)
    (deg : ∀ r s, r+s+1 < n → moment x P r s = 0) : ∀ i j, P i j = 0 := by
  suffices aux : ∀ k : ℕ, k ≤ n → ∀ P : Fin n → Fin n → V,
      (∀ i j, P i j ∈ R i) → (∀ i j, P i j ∈ C j) →
      (∀ r s, r+s+k < 2*n-1 → moment x P r s = 0) → ∀ i j, P i j = 0 by
    exact aux n le_rfl P row col (fun r s e => deg r s (by omega))
  intro k
  induction k with
  | zero =>
    intro _ M _ _ h i j
    exact isolate hx (v := M i) (fun s hs => isolate hx
      (v := fun a => ∑ b, wt x s b • M a b) (fun r hr => h r s (by omega)) i) j
  | succ k ih =>
    intro big M a b h
    let Q := fun i j => (x i - x j)⁻¹ • M i j
    have d (i j) : M i j = (x i - x j) • Q i j := by
      by_cases eq : i = j
      · subst j; simp [sep i _ (a i i) (b i i)]
      exact (smul_inv_smul₀ (sub_ne_zero.mpr (hx.ne eq)) _).symm
    have ra (i j) : Q i j ∈ R i := (R i).smul_mem _ (a i j)
    have cb (i j) : Q i j ∈ C j := (C j).smul_mem _ (b i j)
    have shift (r s) (e : r+s+k < 2*n-1) : moment x Q r s = moment x Q (r+s) 0 := by
      induction s generalizing r with
      | zero => rfl
      | succ s ihs =>
        have t := h r s (by omega)
        rw [step d] at t
        rw [← sub_eq_zero.mp t,ihs (r+1) (by omega),show r+1+s = r+s.succ by omega]
    let U (i) := ∑ j, wt x 0 j • Q i j
    let W (i) := ∑ j, wt x 0 j • Q j i
    have eq (i) : U i = W i := by
      apply sub_eq_zero.mp
      apply isolate hx (v := fun j => U j - W j) _ i
      intro r hr
      simp only [smul_sub,sum_sub_distrib]
      apply sub_eq_zero.mpr
      have t := shift 0 r (by omega)
      rw [zero_add] at t
      change moment x Q r 0 = _
      rw [← t]
      simp only [moment,W,smul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _
    have z (i) : U i = 0 := sep i _
      ((R i).sum_mem fun j _ => (R i).smul_mem _ (ra i j))
      (by rw [eq]; exact (C i).sum_mem fun j _ => (C i).smul_mem _ (cb j i))
    have q := ih (by omega) Q ra cb (by
      intro r s e
      rw [shift r s e]
      exact sum_eq_zero fun i _ => by rw [show (∑ j, wt x 0 j • Q i j) = 0 from z i,smul_zero])
    intro i j
    rw [d,q,smul_zero]
#print axioms descent
end
end Harborth.ParallelSmallOdd
