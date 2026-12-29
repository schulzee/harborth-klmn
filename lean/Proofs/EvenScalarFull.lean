import EvenScalarSecond
namespace Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d : ℕ}
variable {G : Grid K (2*a) (2*d)} {φ : Mask K (2*a) (2*d)}
variable {J F C : Coeff K} {P : ℕ → Tri K} {Z : ℕ → ℕ → ℕ → K}

omit [CharP K 2] in
private theorem cut (d : ℕ) (f : ℕ → K) (z : ∀ q, d+2 ≤ q → f q = 0) :
    (∑ q : Fin (2*d+2), f q.val) = ∑ q : Fin (d+2), f q.val := by
  rw [Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro q _ nq
  exact z q (by simp at nq; omega)

theorem FirstData.full (T : G.FirstData φ J F P Z) (ha : 3 ≤ a) (hd : 3 ≤ d)
    (tot : ∀ p q e h, C p q e h ≠ 0 → e+h+2 ≤ 2*a ∧ p+q+3 ≤ 2*d)
    (quot : ∀ p ≥ d-2, ∀ q e h, C p q e h = A J p q e h) :
    G.X φ J = S a d C Z + G.W φ C P := by
  rw [T.identity ha hd]
  congr 1
  · unfold firstS S
    apply Finset.sum_congr rfl
    intro p _
    rw [cut d (fun q => ∑ e : Fin (a+2), ∑ h : Fin (a+2),
      if q < p.val then C p q e h * Z p q (e.val+h.val+1) else 0)]
    · repeat' first | apply Finset.sum_congr rfl; intro _ _
      rename_i q _ e _ h _
      by_cases lo : d-2 ≤ p.val
      · simp [lo,quot p lo]
      by_cases lt : q.val < p.val
      · by_cases z : C p q e h = 0
        · simp [lo,z]
        have := tot _ _ _ _ z
        simp [lo,T.below_zero ha (by omega : p.val < d-2) lt
          (show e.val+h.val+1 < 2*a by omega)]
      simp [lt]
    intro q hq
    simp [show ¬ q < p.val by omega]
  · unfold firstW W
    apply Finset.sum_congr rfl
    intro p _
    rw [cut d (fun q => ∑ e : Fin (a+2), ∑ h : Fin (a+2),
      C p q e h * G.mom φ (P p) q e (h.val+1))]
    · by_cases lo : d-2 ≤ p.val
      · simp [quot p lo]
      simp [T.below p (by omega),mom,H]
    intro q hq
    by_cases lo : d-2 ≤ p.val
    · apply Finset.sum_eq_zero
      intro e _
      apply Finset.sum_eq_zero
      intro h _
      have z : C p q e h = 0 := by
        by_contra nz; have := tot _ _ _ _ nz; omega
      rw [z,zero_mul]
    simp [T.below p (by omega),mom,H]

#print axioms FirstData.full
end
end Harborth.EvenScalar.Grid
