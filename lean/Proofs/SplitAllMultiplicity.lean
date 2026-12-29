import SplitAllCluster
import PoleCoefficientsMoments
import BundleAllPoly

/-! The exact cluster test, card 129 §3.2. The augmented columns encode
the auxiliary polynomial which interpolates the bracket outputs. -/
namespace Harborth.EvenStage.Cluster
open OrderOne.Shift Finset Polynomial Harborth.Paper1
noncomputable section
variable {K U V : Type} [Field K] [Fintype U] [Fintype V] [DecidableEq V] {N p : ℕ}
    {x : Fin N → K} {M : Fin N → V → U → K}

def augmented (M : Fin N → V → U → K) (i : Fin N) (v : V) : U ⊕ V → K :=
  Sum.elim (M i v) (fun w => if w=v then -1 else 0)

def output (M : Fin N → V → U → K) (x : Fin N → K) (p : ℕ) (z : ℕ → U → K)
    (i : Fin N) (v : V) := ∑ j ∈ range (p+1), ∑ u, M i v u * z j u * x i^j

def MomentRank (x : Fin N → K) (M : Fin N → V → U → K) (p : ℕ) : Prop :=
  ∀ z : ℕ → U → K, (∀ v, ∀ l ≤ N-p-2,
    ∑ i, lagrangeWeight x i * x i^l * output M x p z i v = 0) →
    ∀ j < p+1, ∀ u, z j u = 0

private lemma aug_eq (z : ℕ → U ⊕ V → K) (i : Fin N) (v : V) :
    (∑ j ∈ range (p+1), ∑ u, augmented M i v u * z j u * x i^j) =
      output M x p (fun j u => z j (.inl u)) i v -
      ∑ j ∈ range (p+1), z j (.inr v) * x i ^ j := by
  simp only [output,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp [Fintype.sum_sum_type,augmented,ite_mul,sub_eq_add_neg]

theorem Rate.moments (hx : Function.Injective x) (bound : p+2 ≤ N)
    (full : Rate x (augmented M) univ (p+1)) : MomentRank x M p := by
  intro z hz j hj u
  choose P cap ev using fun v => PoleCoefficients.interpolate_null hx bound
    (fun i => output M x p z i v) (hz v)
  let w (k : ℕ) := Sum.elim (z k) (fun v => (P v).coeff k)
  refine full w ?_ j hj (.inl u)
  intro i _ v
  rw [aug_eq,sub_eq_zero]
  have e := congrArg (fun f : K[X] => f.eval (x i))
    ((P v).as_sum_range_C_mul_X_pow' (show (P v).natDegree < p+1 by have := cap v;omega))
  simpa only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,ev,w,Sum.elim_inl,Sum.elim_inr]
    using e

theorem MomentRank.rate (hx : Function.Injective x) (bound : p+2 ≤ N)
    (full : MomentRank x M p) : Rate x (augmented M) univ (p+1) := by
  intro z hz
  let w (k : ℕ) (u : U) := z k (.inl u)
  let f (v : V) (k : Fin (p+1)) := z k.val (.inr v)
  have e (v : V) (i : Fin N) : output M x p w i v = BundleAll.series (f v) (x i) := by
    have h := hz i (mem_univ _) v
    rw [aug_eq,sub_eq_zero] at h
    unfold BundleAll.series f
    rw [Fin.sum_univ_eq_sum_range (fun j => z j (.inr v) * x i ^ j)]
    exact h
  have eq (j) (hj : j < p+1) (u : U) : w j u = 0 := by
    apply full w _ j hj u
    intro v l hl
    simp only [e,BundleAll.series,mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun k _ => ?_
    have h := PoleCoefficients.power_sum hx (l+k.val) (by omega)
    rw [if_neg (by omega)] at h
    rw [← mul_zero (f v k),← h,mul_sum]
    exact sum_congr rfl fun i _ => by rw [pow_add];ring
  intro j hj u
  cases u with
  | inl u => exact eq j hj u
  | inr v =>
    apply BundleAll.interpolate hx (f v) (A:=p) (by intros; omega) univ
      (by simp;omega) _ ⟨j,hj⟩
    intro i _
    rw [← e,output]
    exact sum_eq_zero fun k hk => sum_eq_zero fun u _ => by rw [eq k (mem_range.mp hk),mul_zero,zero_mul]

theorem full_iff (hx : Function.Injective x) (bound : p+2 ≤ N) :
    Rate x (augmented M) univ (p+1) ↔ MomentRank x M p :=
  ⟨Rate.moments hx bound,MomentRank.rate hx bound⟩

#print axioms full_iff
end
end Harborth.EvenStage.Cluster
