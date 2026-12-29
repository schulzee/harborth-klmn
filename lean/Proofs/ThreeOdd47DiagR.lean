import ThreeOdd47DiagGrid
namespace Harborth.ThreeOdd47.Slot
open Finset MvPolynomial
open Harborth.Even47 (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1) {f : Poly a b}

theorem at_xi (p q : Grid a b) : atPair p q xi = x p.1 + x q.1 := by simp [atPair,xi]

theorem at_X₀ (p q : Grid a b) : atPair p q (X 0) = x p.1 := by simp [atPair]
theorem at_X₁ (p q : Grid a b) : atPair p q (X 1) = y p.2 := by simp [atPair]
theorem at_X₂ (p q : Grid a b) : atPair p q (X 2) = x q.1 := by simp [atPair]
theorem at_X₃ (p q : Grid a b) : atPair p q (X 3) = y q.2 := by simp [atPair]

theorem diag_R (hf : f ∈ directed a b) (hz : ordered G f = 0) :
    R G (xi * X 1 * (f * rev f)) =
    ∑ p : O a, ∑ q : O b, (weight x p * weight y q * atPair (p,q) (p,q) f)^2 * x p * y q := by
  let t : Poly a b := X 0 * X 1 * (f * rev f)
  have h : t ∈ span a b (fun i _ k _ => i+k < 4*a) := by
    unfold t
    rw [show (X 0 * X 1 : Poly a b) = mono 1 1 0 0 by simp [mono]]
    apply mono_span _ _ _ _ (direct_prod hf hf)
    intros; omega
  have hv : ordered G (xi * X 1 * (f * rev f)) = 0 := by
    rw [mul_comm]
    exact ordered_mul G (ordered_mul G hz _) _
  rw [R_col G hv ⟨X 1 * (f * rev f),by ring⟩]
  refine Eq.trans (col_same G (g:=t+rev t) ?_) ?_
  · intro p q r
    simp only [t,map_add,rev_at,at_mul,at_X₀,at_X₁,at_xi]; ring
  rw [complement_col G h,fold_diag]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  simp only [t,at_mul,at_X₀,at_X₁,rev_at]
  ring

theorem xiY_mem : (xi * X 1 : Poly a b) ∈ span a b
    (fun i j k l => i+k ≤ 1 ∧ j+l ≤ 1 ∧ i+l ≤ 1 ∧ j+k ≤ 2) := by
  rw [show (xi * X 1 : Poly a b) = mono 1 1 0 0 + mono 0 1 1 0 by simp [xi,mono]; ring]
  exact Submodule.add_mem _ (mono_mem (by decide)) (mono_mem (by decide))

theorem diag_mask (hf : f ∈ directed a b) :
    R G (xi * X 1 * (f * rev f)) = M G (wz * f * rev f) := by
  have hp : xi * X 1 * (f * rev f) ∈ four a b (4*a) (4*b) (2*a+2*b) (2*a+2*b) := by
    apply span_mul xiY_mem (direct_prod hf hf)
    intros; omega
  rw [mask_rule G hp ⟨X 1 * (f * rev f),by ring⟩,← map_add]
  congr 1
  have rr (f g : Poly a b) : rev (f*g) = rev f * rev g := map_mul (rename flip) _ _
  rw [rr,rr,rr,rev_rev]
  have hxi : rev (xi : Poly a b) = xi := by simp [xi,rev,flip,rename_X,add_comm]
  have hy : rev (X 1 : Poly a b) = X 3 := by simp [rev,flip,rename_X]
  rw [hxi,hy]
  unfold xi wz; ring

#print axioms diag_R
#print axioms diag_mask
end
end Harborth.ThreeOdd47.Slot
