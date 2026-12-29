import SpokeCoupledBoundary
namespace Harborth.BasePaper.Spoke.Coupled
open Harborth.ParallelSmallOdd Harborth.BasePaper.Pencil Finset Polynomial
noncomputable section
variable {K : Type} [Field K] {a d h : ℕ} (G : Grid K (2*a+1) (2*d))

lemma ret_coeff (N x y j n : ℕ) (p : Cell a d) (hn : n ≤ N) :
    (ret G N x y j p).coeff n = G.base p.1 p.2 *
      (G.t p.2 ^ (x+min j d) * G.s p.1 ^ (y+(j-d))) *
        (G.t p.2/(G.t p.2+G.s p.1))^n := by
  rw [ret,baseJet,coeff_mul_C,coeff_C_mul,jet_coeff _ hn]
  ring

variable [CharP K 2]
lemma sides (N x y j n : ℕ) (hx : x < d) (hy : y ≤ a) (hj : j ≤ a+d) (hn : n ≤ N) :
    (∀ i, ∑ t, (ret G N x y j (i,t)).coeff n = moving G N x y j n (.inl i)) ∧
    (∀ t, ∑ i, (ret G N x y j (i,t)).coeff n = moving G N x y j n (.inr t)) := by
  constructor
  · intro i; rw [← finsetSum_coeff]; exact row_return G N x y j hx hj i n hn
  · intro t; rw [← finsetSum_coeff]; exact col_return G N x y j hy hj t n hn

theorem cycle (N ax ay j n : ℕ) (k : Fin (2*h+1)) (hx : ax < d) (hy : ay ≤ a)
    (hj : j ≤ a+d) (hn : n ≤ N) :
    Harborth.Ribbon.cycle Harborth.BasePaper.PL.first Harborth.BasePaper.PL.lastV
      (chain G N ax ay j n k) := by
  obtain ⟨u,v⟩ := sides G N ax ay j n hx hy hj hn
  apply cycle_of_stars
  · intro i
    simp only [Fintype.sum_sum_type,starA,Sum.elim_inl,Sum.elim_inr,chain]
    rw [u]; simp [CharTwo.add_self_eq_zero]
  · intro t
    simp only [Fintype.sum_sum_type,starB,Sum.elim_inl,Sum.elim_inr,chain]
    rw [v]; simp [CharTwo.add_self_eq_zero]
  · intro q
    by_cases e : q = k
    · simp only [Fintype.sum_sum_type,starC,Sum.elim_inl,Sum.elim_inr,chain,e,if_true]
      simp_rw [← u,← v]
      rw [sum_comm,CharTwo.add_self_eq_zero]
    · simp [Fintype.sum_sum_type,starC,chain,e]

theorem moving_zero (N ax ay j : ℕ) (hx : ax < d) (hy : ay ≤ a) (hj : j ≤ a+d)
    (u : Term a d) : moving G N ax ay j 0 u = G.spoke (ax+ay) j u := by
  obtain ⟨r,c⟩ := sides G N ax ay j 0 hx hy hj (Nat.zero_le _)
  have e (x : K) : x^(ax+min j d) * x^(ay+(j-d)) = x^(ax+ay)*x^j := by
    rw [← pow_add,← pow_add,show ax+min j d+(ay+(j-d)) = ax+ay+j by omega]
  rcases u with i|t
  · rw [← r]
    simp only [ret_coeff G _ _ _ _ _ _ (Nat.zero_le _),pow_zero,mul_one]
    have h := Grid.extra G.ht (G.s i) (fun t => (G.diff i t).symm) (ax+min j d) (by omega)
    unfold Grid.base Grid.spoke Grid.w
    rw [denL,Sum.elim_inl,mul_inv,mul_assoc (_ * _) (_ ^ (ax+ay)) (_ ^ j),← e]
    calc
      _ = (den G.s i)⁻¹ * G.s i^(ay+(j-d)) *
          ∑ t, (den G.t t)⁻¹ * (G.t t + G.s i)⁻¹ * G.t t^(ax+min j d) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [h]; ring
  · rw [← c]
    simp only [ret_coeff G _ _ _ _ _ _ (Nat.zero_le _),pow_zero,mul_one]
    have h := Grid.extra G.hs (G.t t) (fun i => G.diff i t) (ay+(j-d)) (by omega)
    unfold Grid.base Grid.spoke Grid.w
    rw [denR,Sum.elim_inr,mul_inv,mul_assoc (_ * _) (_ ^ (ax+ay)) (_ ^ j),← e]
    calc
      _ = (den G.t t)⁻¹ * G.t t^(ax+min j d) *
          ∑ i, (den G.s i)⁻¹ * (G.s i + G.t t)⁻¹ * G.s i^(ay+(j-d)) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by rw [add_comm (G.t t)]; ring
      _ = _ := by rw [h]; ring

#print axioms cycle
#print axioms moving_zero
end
end Harborth.BasePaper.Spoke.Coupled
