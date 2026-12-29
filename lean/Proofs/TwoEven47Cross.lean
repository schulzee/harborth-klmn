import TwoEven47Lift
namespace Harborth.TwoEven47
open Even47 Even47.Cube Finset Polynomial Harborth.EvenStage.Positive.Filtration
noncomputable section
variable {a d j n t v : ℕ}

theorem cross {I : Type} [Fintype I] (nodes : A v → T a d) (hn : Function.Injective nodes)
    (hk : 2 ≤ a+d) (w : I → K a d) (M N : ℕ → I → A v → K a d)
    (h : ∀ e < a+d, ∀ p q, M e p q + N e p q =
      lam (nodes q)^e * (M 0 p q + N 0 p q))
    (hm : ∀ e < a+d, ∀ p, ∀ i < v, ∑ q, weight (fun r => node (.inl (nodes r))) q *
      node (.inl (nodes q))^i * M e p q = 0)
    (hn' : ∀ e < a+d, ∀ q, ∑ p, w p * N e p q = 0) :
    ∀ e < a+d, ∀ q, ∑ p, w p * M e p q = 0 := by
  apply force nodes hn hk (fun e q => ∑ p, w p * M e p q)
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

variable (B : Table a d n) (b : Fin n) {y : Fin n → K a d}
theorem liftA (hk : 2 ≤ a+d) (hy : Function.Injective y)
    {f : PolyBox a d j} (hf : f ∈ space y (localA B j) t)
    (q : A d) {e h i : ℕ} (he : e < n-t) (hh : h < a+d) (hi : i < a+j) :
    ∑ p, weight s p * s p ^ i * xi B b y (.inl p) e h (corner y f p q) = 0 := by
  exact cross Sum.inr Sum.inr_injective hk (fun p => weight s p * s p ^ i)
    (fun m p q => xi B b y (.inl p) e m (corner y f p q))
    (fun m p q => xi B b y (.inr q) e m (corner y f p q))
    (fun _ hm p q => gapA B b hy hf p q he hm)
    (fun _ _ p _ hi => xi_row B b y f p _ _ _ (by omega))
    (fun _ _ q => xi_col B b y f q _ _ _ hi) h hh q

theorem liftB (hk : 2 ≤ a+d) (hy : Function.Injective y)
    {f : PolyBox a d j} (hf : f ∈ space y (localB B j) t)
    (p : A a) {e h i : ℕ} (he : e < n-t) (hh : h < a+d) (hi : i < d+j) :
    ∑ q, weight u q * u q ^ i * xi B b y (.inr q) e h (corner y f p q) = 0 := by
  exact cross Sum.inl Sum.inl_injective hk (fun q => weight u q * u q ^ i)
    (fun m q p => xi B b y (.inr q) e m (corner y f p q))
    (fun m q p => xi B b y (.inl p) e m (corner y f p q))
    (fun m hm q p => by
      rw [add_comm,add_comm (xi B b y (.inr q) e 0 _)]
      exact gapB B b hy hf p q he hm)
    (fun _ _ q _ hi => xi_col B b y f q _ _ _ (by omega))
    (fun _ _ p => xi_row B b y f p _ _ _ hi) h hh p

#print axioms liftA
#print axioms liftB
end
end Harborth.TwoEven47
