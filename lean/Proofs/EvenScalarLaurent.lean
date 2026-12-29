import EvenScalarDifferentiate
namespace Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] {a d i : ℕ} {J : Coeff K}

def stripC (a d : ℕ) (C : Coeff K) (p : ℕ) : Tri K := fun x v y =>
  ∑ e : Fin (a+2), ∑ h : Fin (a+2),
    (line (2*d+2) (fun q => C p q e h) v) * (x^e.val * y^h.val)

theorem expand_W (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))
    (C : Coeff K) (P : ℕ → Tri K) :
    G.W φ C P = G.H φ (fun x v y => y * ∑ p : Fin (d+2), P p x v y * stripC a d C p x v y) := by
  unfold W stripC line
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [H_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm,H_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm,H_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [H_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [← mom_term]
  congr 1
  funext x v y; unfold term; ring

theorem stripC_above (s : StageCaps a d i J) (p : ℕ) (hp : d < p) :
    stripC a d (Q d J) p = 0 := by
  have z (q e h) : Q d J p q e h = 0 := by by_contra w; have := Q_caps s w; omega
  funext x v y; simp [stripC,line,z]

theorem stripC_two_above (s : StageCaps a d i J) (p : ℕ) (hp : d ≤ p) :
    stripC a d (Q₂ d J) p = 0 := by
  have z (q e h) : Q₂ d J p q e h = 0 := by
    by_contra w
    obtain ⟨r,_,z⟩ := Q_nonzero w
    have := Q_caps s z
    omega
  funext x v y; simp [stripC,line,z]

theorem stripC_two_top (s : StageCaps a d i J) (hd : 3 ≤ d) :
    stripC a d (Q₂ d J) (d-1) = stripC a d (Q d J) d := by
  have eq (q e h : ℕ) : Q₂ d J (d-1) q e h = Q d J d q e h := by
    unfold Q₂
    rw [Q,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · simp [show d-1+1=d by omega]
    intro r _ ne
    split
    · by_contra z; have := Q_caps s z; omega
    rfl
  funext x v y
  simp only [stripC,line,eq]

variable [CharP K 2]
theorem stripC_step (s : StageCaps a d i J) (p : ℕ) (x v y : K) :
    stripC a d (Q d J) p x v y = part a d J (p+1) x v y +
      v * stripC a d (Q d J) (p+1) x v y := by
  have eq (e h : ℕ) : line (2*d+2) (fun q => Q d J p q e h) v =
      line (d+2) (fun q => J (p+1) e q h) v +
      v * line (2*d+2) (fun q => Q d J (p+1) q e h) v := by
    rw [← line_cut (n := 2*d+2) (by omega) (fun q => J (p+1) e q h) v (by
      intro q hq; by_contra z; have := s _ _ _ _ z; omega)]
    have rec' := line_rec (show 0 < 2*d+2 by omega) (fun q => J (p+1) e q h)
      (fun q => Q d J p q e h) (fun q => Q d J (p+1) q e h) v
      (by by_contra z; have := Q_caps s z; omega) (by
        unfold Q
        rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
        · simp
        intro j _ ne; simp [ne]) (fun j => Q_rec s p j e h)
    rw [rec',add_assoc,CharTwo.add_self_eq_zero,add_zero]
  simp only [stripC,eq,add_mul,Finset.sum_add_distrib,part,Fintype.sum_prod_type,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_comm (f := fun (g : Fin (d+2)) (h : Fin (a+2)) => term (J (p+1) e g h) e g h x v y)]
    apply Finset.sum_congr rfl
    intro h _
    unfold line
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun g _ => by unfold term; ring
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun h _ => by ring

#print axioms stripC_step
end
end Harborth.EvenScalar.Grid
