import SpokeCoupledCycle
import SpokeCoupledTop
namespace Harborth.BasePaper.Spoke.Coupled
open Harborth.ParallelSmallOdd Finset Polynomial Pencil
noncomputable section
variable {K : Type} [Field K] {a d h m n b : ℕ}
  {F : PolyMat K a d h} {z : Fin (2*h+1) → K}
  {G : Grid K (2*a+1) (2*d)} {D : TripArc.Stars (2*a+1) (2*d) (2*h+1)}

lemma mixed_vanish (van : Vanish G z D F) (N ax ay : ℕ)
    (k : Fin (2*h+1)) (u : Term a d) (v : Cell a d)
    (hv : Meets D (starC k u) (.inl v)) :
    ∑ p, ∑ q, bundle F N p q
      (fun r => moving G N ax ay p.j r u * gg q (G.t v.2) (G.s v.1)) (z k) = 0 := by
  have e := congrArg (fun f : K[X] =>
    (f * (weight G N ax ay u).comp (X * C (z k))).coeff N) (van _ _ hv)
  simp only [sum_mul,finsetSum_coeff,sample_spoke,zero_mul,coeff_zero] at e
  refine Eq.trans ?_ e
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [show sample G z (.inl v) q = gp q (G.t v.2) (G.s v.1) by rfl, mixed_coeff]
  unfold bundle
  simp only [mul_assoc]

lemma bundle_congr (ord : Orders F m n) (strict : n < m) (bn : b ≤ n)
    (p q : Index a d h) (Y W : ℕ → K) (x : K)
    (e : h+b < q.k → ∀ r ≤ n-b, Y r = W r) :
    bundle F (n-b) p q Y x = bundle F (n-b) p q W x := by
  unfold bundle
  refine sum_congr rfl fun t _ => ?_
  by_cases ne : (F p q).coeff t = 0
  · simp [ne]
  have := ord.mixed ne
  split
  · rw [e (by omega) _ (Nat.sub_le ..)]
  · rfl

lemma bundle_sum {ι : Type} [Fintype ι] (N : ℕ) (p q : Index a d h)
    (Y : ι → ℕ → K) (x : K) :
    bundle F N p q (fun t => ∑ i, Y i t) x =
      ∑ i, bundle F N p q (Y i) x := by
  unfold bundle
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun t _ => ?_
  split <;> simp_all only [mul_sum,if_true,if_false,sum_const_zero]

lemma bundle_mul (N : ℕ) (p q : Index a d h) (Y : ℕ → K) (x c : K) :
    bundle F N p q (fun t => Y t * c) x = bundle F N p q Y x * c := by
  unfold bundle
  rw [sum_mul]
  refine sum_congr rfl fun t _ => ?_
  split <;> simp [mul_assoc]

lemma top_incident [CharP K 2] (ord : Orders F m n) (strict : n < m)
    (hz : Function.Injective z) (van : Vanish G z D F) (hd : 0 < d)
    (depth : ∀ p q, U F n p q ≠ 0 → h ≤ p.k+b)
    (u : Term a d) (v : Cell a d) (hv : ∀ k, Meets D (starC k u) (.inl v)) :
    highest (U F n) b (G.w u) (G.t v.2) (G.s v.1) = 0 := by
  have z₀ := top (b:=b) ord strict hz
    (fun p q r => moving G (n-b) 0 0 p.j r u * gg q (G.t v.2) (G.s v.1))
    (fun i => mixed_vanish van _ _ _ i u v (hv i))
  have ne := den_ne G.distinct u
  apply mul_left_cancel₀ (inv_ne_zero ne)
  rw [mul_zero]
  refine Eq.trans ?_ ((congrArg (fun x => x / (G.t v.2+G.s v.1)^(b+1)) z₀).trans (zero_div _))
  simp only [highest,mul_sum,Finset.sum_div]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases e : U F n p q = 0
  · simp [e]
  have cap := depth p q e
  by_cases eq : p.k+b = h
  · rw [if_pos eq, if_pos eq.le,show h-b-p.k = 0 by omega,
      moving_zero _ _ _ _ _ hd (by omega) p.hj]
    simp only [Grid.spoke,zero_add,pow_zero,mul_one,Grid.w]
    ring
  · rw [if_neg eq, if_neg (by omega : ¬p.k+b ≤ h),mul_zero,zero_div]

theorem incidence [CharP K 2] (ord : Orders F m n) (strict : n < m)
    (hz : Function.Injective z) (van : Vanish G z D F) (hd : 0 < d)
    (depth : ∀ p q, U F n p q ≠ 0 → h ≤ p.k+b) :
    Incidence G (U F n) b := by
  intro i j
  constructor
  · exact top_incident ord strict hz van hd depth (.inl i) (i,j) (fun k =>
      .inl (by simp [starC,Upper.Separate,Upper.ends]))
  · exact top_incident ord strict hz van hd depth (.inr j) (i,j) (fun k =>
      .inl (by simp [starC,Upper.Separate,Upper.ends]))

#print axioms incidence
end
end Harborth.BasePaper.Spoke.Coupled
