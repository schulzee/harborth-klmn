import TripPeelWeight

namespace Harborth.TripArc.Peel
open Harborth.MainConjecture Harborth.Upper Cut Finset
open scoped Classical
noncomputable section
variable {l m n k : ℕ} (D : Drawing l m n) (c : Fin k ↪ Fin n) (t : ℝ)
abbrev sub := D.pull (.refl _) (.refl _) c

theorem edge_score (e f : Edge l m k) : score (sub D c) e f =
    score D (Drawing.edges (.refl _) (.refl _) c e) (Drawing.edges (.refl _) (.refl _) c f) := by
  simp only [sub,score,Drawing.pull_hits]

theorem keep_touch (i : Fin k) : touch (sub D c) t i = touch D t (c i) := by
  unfold touch touchA touchB cross
  simp_rw [edge_score]
  rfl

theorem keep_pair (i j : Fin k) : pairCost (sub D c) t i j = pairCost D t (c i) (c j) := by
  have e (a : Fin k) (p : Fin (l+m)) :
      Drawing.edges (.refl (Fin l)) (.refl (Fin m)) c (star a p) = star (c a) p := by
    simp only [star,cutC,merge]
    cases finSumFinEquiv.symm p <;> rfl
  unfold pairCost
  simp_rw [edge_score,e]

theorem keep_core : Bip.count (ab.draw (sub D c)) = Bip.count (ab.draw D) := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [Cut.double,Cut.double]
  unfold block
  simp_rw [edge_score]
  rfl

theorem split_real (u v : Fin n)
    (part : ∀ g : Fin n → ℕ, (∑ i, g i) = g u + g v + ∑ i, g (c i))
    (f : Fin n → ℝ) :
    (∑ i, f i) = f u + f v + ∑ i, f (c i) := by
  have eq (j : Fin n) :
      (∑ i : Fin n, if i = j then (1:ℝ) else 0) =
      (if u = j then 1 else 0) + (if v = j then 1 else 0) +
      ∑ i, if c i = j then 1 else 0 := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (part (fun i => if i = j then 1 else 0))
    simpa using h
  have h := sum_congr (s₁:=univ) rfl (fun j _ => congrArg (· * f j) (eq j))
  simp only [add_mul,sum_mul,ite_mul,one_mul,zero_mul,sum_add_distrib] at h
  rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun j i => if c i = j then f j else 0)] at h
  simpa using h

theorem lost (u v : Fin n) (ht : 0 < t)
    (part : ∀ g : Fin n → ℕ, (∑ i, g i) = g u + g v + ∑ i, g (c i)) :
    total (sub D c) t + (touch D t u + touch D t v) +
      (∑ i, (pairCost D t u (c i) + pairCost D t v (c i))) ≤ total D t := by
  unfold total
  simp_rw [keep_core,keep_touch,keep_pair]
  rw [split_real c u v part (touch D t),split_real c u v part (fun i => ∑ j, pairCost D t i j)]
  simp_rw [split_real c u v part (pairCost D t _),sum_add_distrib,
    pair_symm D t (c _) u,pair_symm D t (c _) v]
  linarith only [pair_nonneg D t ht u u,pair_nonneg D t ht u v,
    pair_nonneg D t ht v u,pair_nonneg D t ht v v]

#print axioms lost
end
end Harborth.TripArc.Peel
