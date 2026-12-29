import ThreeOdd47LiftXi
namespace Harborth.ThreeOdd47.Mixed
open Harborth.Even47 (F weight)
open Finset Polynomial Harborth.EvenStage.Positive.Filtration
noncomputable section
variable {a d j n t v : ℕ}

theorem cross (hv : 0 < v) {I : Type} [Fintype I] (nodes : O v → T a d) (hn : Function.Injective nodes)
    (hk : 3 ≤ a+d+1) (w : I → K a d) (M N : ℕ → I → O v → K a d)
    (h : ∀ e < a+d+1, ∀ p q, M e p q + N e p q =
      lam (nodes q)^e * (M 0 p q + N 0 p q))
    (hm : ∀ e < a+d+1, ∀ p, ∀ i < v, ∑ q, weight (fun r => node (.inl (nodes r))) q *
      node (.inl (nodes q))^i * M e p q = 0)
    (hn' : ∀ e < a+d+1, ∀ q, ∑ p, w p * N e p q = 0) :
    ∀ e < a+d+1, ∀ q, ∑ p, w p * M e p q = 0 := by
  apply force hv nodes hn hk (fun e q => ∑ p, w p * M e p q)
  · intro e he q
    have h' := congrArg (fun f : I → K a d => ∑ p, w p * f p)
      (funext fun p => h e he p q)
    simp only [mul_add,sum_add_distrib,mul_left_comm (w _) (lam _ ^ e),hn' e he,
      hn' 0 (by omega),add_zero,mul_zero,← mul_sum] at h'
    exact h'
  · intro e he i hi
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun p _ => ?_
    rw [← mul_zero (w p),← hm e he p i hi,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable (B : B1 a d n) (b : Fin n) {u : Fin n → K a d}
theorem liftA (hj : j ≤ min a d) (hd : 0 < d) (hk : 3 ≤ a+d+1) (hy : Function.Injective u)
    {f : PolyBox (a+1-j) (d-j) a d} (hf : f ∈ space u (localA (RingHom.id _) B j) t)
    (q : O d) {e h i : ℕ} (he : e < n-t) (hh : h < a+d+1) (hi : i < a+j) :
    ∑ p, weight x p * x p ^ i * xi B b u (.inl p) e h (corner u f p q) = 0 := by
  exact cross hd Sum.inr Sum.inr_injective hk (fun p => weight x p * x p ^ i)
    (fun m p q => xi B b u (.inl p) e m (corner u f p q))
    (fun m p q => xi B b u (.inr q) e m (corner u f p q))
    (fun _ hm p q => gapA B b hy hf p q he hm)
    (fun _ _ p _ hi => xi_row B b u f p _ _ _ (by omega))
    (fun _ _ q => xi_col B b u f q _ _ _ (by omega)) h hh q

theorem liftB (hj : j ≤ min a d) (ha : 0 < a) (hk : 3 ≤ a+d+1) (hy : Function.Injective u)
    {f : PolyBox (a-j) (d+1-j) a d} (hf : f ∈ space u (localB (RingHom.id _) B j) t)
    (p : O a) {e h i : ℕ} (he : e < n-t) (hh : h < a+d+1) (hi : i < d+j) :
    ∑ q, weight y q * y q ^ i * xi B b u (.inr q) e h (corner u f p q) = 0 := by
  exact cross ha Sum.inl Sum.inl_injective hk (fun q => weight y q * y q ^ i)
    (fun m q p => xi B b u (.inr q) e m (corner u f p q))
    (fun m q p => xi B b u (.inl p) e m (corner u f p q))
    (fun m hm q p => by
      rw [add_comm,add_comm (xi B b u (.inr q) e 0 _)]
      exact gapB B b hy hf p q he hm)
    (fun _ _ q _ hi => xi_col B b u f q _ _ _ (by omega))
    (fun _ _ p => xi_row B b u f p _ _ _ (by omega)) h hh p

#print axioms liftA
#print axioms liftB
end
end Harborth.ThreeOdd47.Mixed

