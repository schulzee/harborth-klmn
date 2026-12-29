import EvenScalarLate
import EvenScalarDimension
namespace Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d i : ℕ} {J F : Coeff K}
variable {G : Grid K (2*a) (2*d)} {φ : Mask K (2*a) (2*d)}
variable {P : ℕ → Tri K} {Z : ℕ → ℕ → ℕ → K}
variable (T : G.LateData φ i J F P Z)

omit [CharP K 2] in
private theorem pick {n t u : ℕ} (ht : t < n) (hu : u < n) (ne : t ≠ u)
    (f : ℕ → K) (z : ∀ r, r ≠ t → r ≠ u → f r = 0) :
    (∑ r : Fin n, f r.val) = f t + f u := by
  have hne : (⟨t,ht⟩ : Fin n) ≠ ⟨u,hu⟩ := by simp [ne]
  rw [← Finset.sum_subset (Finset.subset_univ ({⟨t,ht⟩,⟨u,hu⟩} : Finset (Fin n)))]
  · rw [Finset.sum_pair hne]
  intro p _ np
  simp only [Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff] at np
  exact z p (by tauto) (by tauto)

include T in
omit [CharP K 2] in
theorem LateData.exceptional (hd : 3 ≤ d) (e h : ℕ) :
    (∑ p : Fin (d+2), ∑ q : Fin (2*d+2), extra P J p q e h G φ) =
    A J (d-2) (d-2) e h * G.fixedMom φ P (d-2) (e+h+1) +
    (A J (d-2) (d-1) e h + A J (d-1) (d-2) e h) * G.fixedMom φ P (d-1) (e+h+1) := by
  have z (p q : ℕ) (out : (p ≠ d-2 ∧ p ≠ d-1) ∨ (q ≠ d-2 ∧ q ≠ d-1)) :
      extra P J p q e h G φ = 0 := by
    by_cases w : Q d J p q e h = 0
    · simp [extra,w]
    have := Q_caps T.caps w
    unfold extra
    rw [if_neg (by omega),if_neg (by omega)]
  let E (p : ℕ) := ∑ q : Fin (2*d+2), extra P J p q e h G φ
  have eq (p : ℕ) : E p = extra P J p (d-2) e h G φ + extra P J p (d-1) e h G φ :=
    pick (t := d-2) (u := d-1) (n := 2*d+2) (by omega) (by omega) (by omega)
      (fun q => extra P J p q e h G φ) fun q s t => z p q (.inr ⟨s,t⟩)
  rw [pick (t := d-2) (u := d-1) (n := d+2) (by omega) (by omega) (by omega) E
    (fun p s t => Finset.sum_eq_zero fun q _ => z p q (.inl ⟨s,t⟩)),eq,eq]
  have lt : d-2 < d-1 := by omega
  simp [extra,lt,lt.le,lt.ne',Q_eq T.caps hd (d-2) le_rfl,
    Q_eq T.caps hd (d-1) lt.le,add_mul,add_assoc]

include T in
theorem LateData.first [Infinite K] (ha : 3 ≤ a) (hd : 3 ≤ d) :
    S a d (Q d J) Z = G.W φ (Q d J) P := by
  rw [← sub_eq_zero,CharTwo.sub_eq_add]
  unfold S W
  simp only [← Finset.sum_add_distrib,T.compare ha hd]
  let E (p : Fin (d+2)) (q : Fin (2*d+2)) (e h : Fin (a+2)) := extra P J p q e h G φ
  have swap (p : Fin (d+2)) :
      (∑ q, ∑ e, ∑ h, E p q e h) = ∑ e, ∑ h, ∑ q, E p q e h := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
  change (∑ p, ∑ q, ∑ e, ∑ h, E p q e h) = 0
  simp_rw [swap]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (f := fun p h => ∑ q, E p q _ h)]
  simp only [E,T.exceptional hd,Finset.sum_add_distrib]
  have u := moments_of_identity
    (fun j : Fin (a+2) × Fin (a+2) => A J (d-2) (d-2) j.1 j.2)
    (fun j => j.1.val+j.2.val) (by
      intro x
      simpa [Fintype.sum_prod_type,pow_add,diag] using T.alt (d-2) x)
    (fun n => G.fixedMom φ P (d-2) (n+1))
  have v := moments_of_identity
    (fun j : Fin (a+2) × Fin (a+2) => A J (d-2) (d-1) j.1 j.2 + A J (d-1) (d-2) j.1 j.2)
    (fun j => j.1.val+j.2.val) (by
      intro x
      simpa [corr,show d-2 < d-1 by omega,show ¬d-1 < d-2 by omega]
        using diagonal_identity T.alt (d-1) x)
    (fun n => G.fixedMom φ P (d-1) (n+1))
  rw [Fintype.sum_prod_type] at u v
  rw [u,v,zero_add]

#print axioms LateData.first
end
end Harborth.EvenScalar.Grid
