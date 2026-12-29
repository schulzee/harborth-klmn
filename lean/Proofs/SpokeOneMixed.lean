import SpokeOneBlocks
namespace Harborth.BasePaper.Spoke.One
open Harborth.ParallelSmallOdd Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] {d h : ℕ}

def Sparse (F : Mat K d h) : Prop := ∀ p q, F p q ≠ 0 →
  (p.k < h ∧ q.k = h+1) ∨ (p.k = h+1 ∧ q.k < h)

lemma side_eval (G : Grid K 3 (2*d)) (F : Mat K d h) (sp : Sparse F)
    (u v : Grid.Term 3 (2*d)) (x y : K) :
    y^(h+1) * ev _ (G.w u) (G.w v) (series (side F) x) =
      ∑ p, ∑ q, F p q * e0 p (G.w u) x * e1 q G v y := by
  unfold series side
  rw [contract,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  by_cases z : F p q = 0
  · simp [z]
  simp only [ev_apply,evalBiv_monoBiv,jj]
  rcases sp p q z with ⟨hp,hq⟩|⟨hp,hq⟩
  · simp [e0,e1,hp,hp.le,hq]; ring
  · simp [e0,hp]

lemma mixed [CharP K 2] (F : Mat K d h) (sp : Sparse F) (r x t s : K) (ne : s ≠ t)
    (z : (∑ p, ∑ q, F p q * e0 p r x * g0 q t s) = 0) :
    vec _ (fun i => r^i) (fun i => Grid.lift d i t s) (series (side F) x) = 0 := by
  have diff : t+s ≠ 0 := by rw [← CharTwo.sub_eq_add]; exact sub_ne_zero.mpr ne.symm
  apply mul_left_cancel₀ diff
  rw [mul_zero,← mul_zero t,← z]
  unfold series side
  rw [contract,mul_sum,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  by_cases zz : F p q = 0
  · simp [zz]
  rcases sp p q zz with ⟨hp,hq⟩|⟨hp,hq⟩
  · obtain ⟨a,b⟩ := q.high (by omega)
    have eq : t ^ q.j = t ^ (q.j-1) * t := by rw [← pow_succ, Nat.sub_add_cancel a]
    simp only [hp,hq,vec_mono,jj,Grid.lift,min_eq_left b,Nat.sub_eq_zero_of_le b,
      pow_zero,mul_one,e0,g0,hp.le,eq]
    simp
    ring
  · simp [e0,hp]

lemma first_eval (G : Grid K 3 (2*d)) (F H : Mat K d h) (sp : Sparse F)
    (sym : ∀ p q, F p q = F q p) (u v : Grid.Term 3 (2*d)) (x y : K) :
    ev _ (G.w u) (G.w v) (first (mid H) (side F) (rev F) x y) =
    ∑ p, ∑ q, (H p q * e0 p (G.w u) x * e0 q (G.w v) y +
      F p q * e1 p G u x * e0 q (G.w v) y +
      F p q * e0 p (G.w u) x * e1 q G v y) := by
  rw [first,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,eval_rev,
    mid_eval,side_eval G F sp,side_eval G F sp]
  simp only [sum_add_distrib]
  rw [add_right_comm]
  congr 2
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [sym p q]
  ring

end
end Harborth.BasePaper.Spoke.One
