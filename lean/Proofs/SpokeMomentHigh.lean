import SpokeMomentCoeff

namespace Harborth.ParallelSmallOdd.Grid
open Harborth.Paper1 Harborth.BasePaper.Pencil Harborth.Upper Finset
noncomputable section
variable {K I : Type} [Field K] [CharP K 2] [Fintype I] {l m d b h : ℕ}
  (G : Grid K l m) (D : TripArc.Stars l m (2*h+1))

theorem spoke_matrix_total (hd : 0 < d) (hm : m = 2*d) (hl : l + 2*d = 2*b+3)
    {x : Fin (2*h+1) → K} (hx : Function.Injective x)
    (j : I → Fin (b+2)) (k : I → ℕ)
    (key : ∀ p q, j p = j q → k p = k q → p = q)
    (W : I → I → K) (sym : ∀ p q, W p q = W q p)
    (bound : ∀ p q, W p q ≠ 0 → k p + k q ≤ 2*h)
    (zero : ∀ i l u v, u = v ∨ D.matrix K (starC i u) (starC l v) ≠ 0 →
      ev _ (G.w u) (G.w v) (radial x k W (fun p q => monoBiv (j p) (j q)) i l) = 0)
    (left : ∀ e : ℕ, 0 < e → e ≤ h → ∀ r < h+e,
      ∑ i, wt x r i • (∑ p, ∑ q, if k q = h+e then
        (W p q * x i ^ k p) • pair (G.S i) (G.U d) D b (monoBiv (j p) (j q)) else 0) = 0)
    (right : ∀ e : ℕ, 0 < e → e ≤ h → ∀ r < h+e,
      ∑ i, wt x r i • (∑ p, ∑ q, if k q = h+e then
        (W p q * x i ^ k p) • pair (G.U d) (G.S i) D b (monoBiv (j q) (j p)) else 0) = 0) :
    W = 0 := by
  apply radial_inj k W hx bound j key
  apply G.spoke_total D hd hm hl hx _ zero (radial_total k W hx bound _)
  · intro r s hrs hs
    have z := coeff_high hx k W bound (fun i p q =>
      pair (G.S i) (G.U d) D b (monoBiv (j p) (j q))) left r s hrs hs
    simpa only [radial,map_sum,map_smul] using z
  · intro r s hrs hr
    rw [moment_flip]
    have z := coeff_high hx k W bound (fun i p q =>
      pair (G.U d) (G.S i) D b (monoBiv (j q) (j p))) right s r (by omega) hr
    refine Eq.trans ?_ z
    congr 1
    funext i t
    simp only [radial,map_sum,map_smul]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [sym q p,mul_right_comm]

#print axioms spoke_matrix_total
end
end Harborth.ParallelSmallOdd.Grid
