import EvenScalarLaurent
namespace Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] {a d i : ℕ} {J : Coeff K}

private theorem three (f : ℕ → K) {b : ℕ} (h : b+2 < d+2)
    (lo : ∀ r < b, f r = 0) (hi : ∀ r, b+2 < r → r < d+2 → f r = 0) :
    (∑ r : Fin (d+2), f r.val) = f b + f (b+1) + f (b+2) := by
  let u : Fin (d+2) := ⟨b,by omega⟩
  let v : Fin (d+2) := ⟨b+1,by omega⟩
  let w : Fin (d+2) := ⟨b+2,h⟩
  have ne : u ∉ ({v,w} : Finset (Fin (d+2))) := by simp [u,v,w]
  have ne' : v ≠ w := by simp [v,w]
  rw [← Finset.sum_subset (Finset.subset_univ ({u,v,w} : Finset (Fin (d+2))))]
  · rw [Finset.sum_insert ne,Finset.sum_pair ne',add_assoc]
  intro p _ np
  simp only [Finset.mem_insert,Finset.mem_singleton,u,v,w,Fin.ext_iff] at np
  by_cases low : p.val < b
  · exact lo p low
  exact hi p (by omega) p.isLt

variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))

theorem P₀_top (hd : 3 ≤ d) (J : Coeff K) (x v y : K) :
    G.P₀ J d x v y = part a d J (d-1) x v y + G.τ * part a d J d x v y +
      G.μ (2*d+1) * part a d J (d+1) x v y := by
  unfold P₀
  rw [three (fun f => G.μ (f+d) * part a d J f x v y)
    (show d-1+2 < d+2 by omega) _ (by intro r hr le; omega)]
  · rw [show d-1+1 = d by omega,show d-1+2 = d+1 by omega,
      G.mu_top (show d-1+d+1 = 2*d by omega),one_mul,
      show d+d=2*d by omega,G.mu_next,show d+1+d = 2*d+1 by omega]
  intro r hr; rw [G.mu_zero (by omega),zero_mul]

variable [CharP K 2]
private theorem algebra (B D U t z v : K) :
    U * (B + v * (D + v * U)) + (D+t*U) * (D+v*U) +
      (B+t*D+z*U) * U = D^2 + (z+v*t+v^2) * U^2 := by
  linear_combination CharTwo.add_self_eq_zero (U * B) +
    CharTwo.add_self_eq_zero (U * v * D) + CharTwo.add_self_eq_zero (t * D * U)

theorem W_one (s : StageCaps a d i J) (hd : 3 ≤ d) :
    G.W φ (Q d J) (G.P₀ J) = G.horizontal φ (part a d J d) (part a d J (d+1)) := by
  rw [expand_W,horizontal]
  congr 1
  funext x v y
  congr 1
  rw [three (fun p => G.P₀ J p x v y * stripC a d (Q d J) p x v y)
    (show d-2+2 < d+2 by omega) _ _]
  · rw [show d-2+1 = d-1 by omega,show d-2+2 = d by omega,G.P₀_low hd,G.P₀_high hd,
      G.P₀_top hd,stripC_step s (d-2),show d-2+1 = d-1 by omega,
      stripC_step s (d-1),show d-1+1 = d by omega,stripC_step s d,
      stripC_above s (d+1) (by omega)]
    simp only [Pi.zero_apply,mul_zero,add_zero]
    exact algebra _ _ _ _ _ _
  · intro r lo; simp [G.P₀_below J r lo]
  intro r hi _; simp [stripC_above s r (by omega)]

theorem W_two (s : StageCaps a d i J) (hd : 3 ≤ d) :
    G.W φ (Q₂ d J) (G.P₁ J) = G.horizontal φ (part a d J (d+1)) 0 := by
  rw [expand_W,horizontal]
  congr 1
  funext x v y
  rw [Finset.sum_eq_single_of_mem (⟨d-1,by omega⟩ : Fin (d+2)) (Finset.mem_univ _)]
  · simp only [stripC_two_top s hd,stripC_step s d,stripC_above s (d+1) (by omega)]
    simp [P₁,sq]
  intro p _ ne
  simp only [Ne,Fin.ext_iff] at ne
  by_cases lo : p.val < d-1
  · simp [P₁,lo]
  simp [stripC_two_above s p (by omega)]

#print axioms W_one
#print axioms W_two
end
end Harborth.EvenScalar.Grid
