import EvenScalarProjection
namespace Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] {a d i : ℕ}
variable {J L : Coeff K}
def Divide (J L : Coeff K) :=
  ∀ f e g h, J f e g h = (if 0 < e then L f (e-1) g h else 0) +
    (if 0 < h then L f e g (h-1) else 0)

private theorem shifted (r : ℕ) (x : K) (u v : ℕ → K) (endp : v r = 0)
    (z : u 0 = 0) (step : ∀ j, u (j+1) = x * v j) :
    (∑ j : Fin (r+1), u j.val) = x * ∑ j : Fin (r+1), v j.val := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc (fun j : Fin (r+1) => v j.val)]
  simp [step,endp,z,Finset.mul_sum]

theorem part_div (s : StageCaps a d (i+1) L) (div : Divide J L) (f : ℕ) :
    part a d J f = w (part a d L f) := by
  funext x v y
  unfold Divide at div
  simp only [part,Fintype.sum_prod_type,div,w,term,add_mul,Finset.sum_add_distrib]
  congr 1
  · apply shifted (a+1) x (fun e => ∑ g : Fin (d+2), ∑ h : Fin (a+2),
      (if 0 < e then L f (e-1) g h else 0) * (x^e * v^g.val * y^h.val))
      (fun e => ∑ g : Fin (d+2), ∑ h : Fin (a+2), L f e g h * (x^e * v^g.val * y^h.val))
    · have z (g h : ℕ) : L f (a+1) g h = 0 := by by_contra nz; have := s _ _ _ _ nz; omega
      simp [z]
    · simp
    intro j
    simp only [Nat.succ_pos,if_true,Nat.add_sub_cancel,Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => by ring
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  apply shifted (a+1) y (fun h => (if 0 < h then L f e g (h-1) else 0) *
      (x^e.val * v^g.val * y^h)) (fun h => L f e g h * (x^e.val * v^g.val * y^h))
  · have z : L f e g (a+1) = 0 := by by_contra nz; have := s _ _ _ _ nz; omega
    simp [z]
  · simp
  intro j
  simp only [Nat.succ_pos,if_true,Nat.add_sub_cancel]
  ring

theorem poly_div (s : StageCaps a d (i+1) L) (div : Divide J L) (u x v y : K) :
    poly a d J u x v y = (x+y) * poly a d L u x v y := by
  simp only [poly,part_div s div,w,Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by ring

#print axioms part_div
end
end Harborth.EvenScalar.Grid
