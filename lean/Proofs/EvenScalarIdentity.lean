import EvenScalarFirst
namespace Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d : ℕ}
variable {G : Grid K (2*a) (2*d)} {φ : Mask K (2*a) (2*d)}
variable {J F : Coeff K} {P : ℕ → Tri K} {Z : ℕ → ℕ → ℕ → K}
variable (T : G.FirstData φ J F P Z)

include T in
theorem FirstData.sum_delta (ha : 3 ≤ a) (hd : 3 ≤ d) :
    firstS a d J Z + G.firstW φ J P =
      ∑ p : Fin (d+2), G.H φ (fun x v y => y * (P p x v y * Δ a d J p x v y)) := by
  rw [T.swap ha hd,add_comm]
  unfold firstW Δ
  simp only [← Finset.sum_add_distrib,Finset.mul_sum,mul_add]
  apply Finset.sum_congr rfl
  intro p _
  rw [H_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [H_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [H_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [H_add_tri,mom_term,mom_term]; rfl

theorem Δ_top (s : Supported a d J) {p : ℕ} (hp : d ≤ p) :
    Δ a d J p = 0 := by
  funext x v y
  unfold Δ
  change _ = (0 : K)
  apply Finset.sum_eq_zero
  intro q _
  apply Finset.sum_eq_zero
  intro e _
  apply Finset.sum_eq_zero
  intro h _
  by_cases lt : q.val < p
  · rw [corr,if_pos lt]
    by_cases z : A J p q e h = 0
    · simp [z,term]
    have := A_top s hp z
    rw [min_eq_left (by omega),Nat.sub_eq_zero_of_le (by omega),Nat.add_zero h.val,
      CharTwo.add_self_eq_zero]
  have z : A J p q e h = 0 := by
    by_contra nz; have := A_top s hp nz; omega
  have r : A J q p e h = 0 := by
    by_contra nz; have := A_top s (by omega) nz; omega
  simp [corr,lt,z,r,term]

include T in
theorem FirstData.identity (ha : 3 ≤ a) (hd : 3 ≤ d) :
    G.X φ J = firstS a d J Z + G.firstW φ J P := by
  rw [T.sum_delta ha hd]
  let u : Fin (d+2) := ⟨d-2,by omega⟩
  let t : Fin (d+2) := ⟨d-1,by omega⟩
  have ne : u ≠ t := by simp [u,t]; omega
  rw [← Finset.sum_subset (Finset.subset_univ ({u,t} : Finset (Fin (d+2))))]
  · rw [Finset.sum_pair ne]
    simp only [u,t,T.low,T.high,X,scalar]
    rw [← H_add_tri]
    simp only [mul_add]
  intro p _ np
  simp only [Finset.mem_insert, Finset.mem_singleton,u,t,Fin.ext_iff] at np
  by_cases lo : p.val < d-2
  · simp [T.below p lo,H]
  simp [Δ_top T.supp (show d ≤ p.val by omega),H]

#print axioms FirstData.identity
end
end Harborth.EvenScalar.Grid
