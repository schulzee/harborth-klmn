import Even47Rank
import Mathlib
namespace Harborth.Even47.Cube
open Finset Polynomial Matrix
noncomputable section
variable {R I J : Type} [CommRing R] [IsDomain R] [Fintype I] [Fintype J]
theorem rank_test (A : Matrix J I R[X]) (B : Matrix I J R[X]) (b : ℕ)
    (lo : ∀ i j c, c < b → ((A*B) i j).coeff c = 0)
    (diag : ∀ i, ((A*B) i i).coeff b ≠ 0)
    (off : ∀ i j, i ≠ j → ((A*B) i j).coeff b = 0) :
    Fintype.card J ≤ Fintype.card I := by
  classical
  choose q hq using fun i j => X_pow_dvd_iff.mpr (lo i j)
  let Q := Matrix.of q
  have hh : A*B = (X : R[X])^b • Q := by apply Matrix.ext; intro i j; exact hq i j
  have e (i j : J) : constantCoeff (Q i j) = ((A*B) i j).coeff b := by
    rw [hq]; change (Q i j).coeff 0 = _
    simpa [Q] using (coeff_X_pow_mul (q i j) b 0).symm
  have h : constantCoeff.mapMatrix Q = Matrix.diagonal (fun i => ((A*B) i i).coeff b) := by
    ext i j
    change constantCoeff (Q i j) = _
    rw [e,diagonal_apply]
    split
    · subst j; rfl
    · exact off i j ‹_›
  have hne : Q.det ≠ 0 := by
    intro he
    have z := constantCoeff.map_det Q
    rw [he,map_zero,h,det_diagonal] at z
    exact (prod_ne_zero_iff.mpr fun i _ => diag i) z.symm
  have hdet : (A*B).det ≠ 0 := by
    rw [hh, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ X_ne_zero)) hne
  rw [← rank_of_det_ne_zero hdet]
  exact (rank_mul_le_left A B).trans A.rank_le_card_width


omit [IsDomain R] in
theorem hasse_map {S : Type} [CommRing S] (p : R[X]) (φ : R →+* S) (b : ℕ) :
    hasseDeriv b (p.map φ) = (hasseDeriv b p).map φ := by
  ext n
  simp [hasseDeriv_coeff]

def shiftQ (A B : I → R[X]) : R[X][X] :=
  ∑ i, C (A i) * taylor X ((B i).map C)

omit [IsDomain R] in
theorem shift_coeff (A B : I → R[X]) (b : ℕ) :
    (shiftQ A B).coeff b = ∑ i, A i * hasseDeriv b (B i) := by
  simp only [shiftQ, finsetSum_coeff, coeff_C_mul, taylor_coeff, hasse_map,
    eval_map, eval₂_C_X]

omit [IsDomain R] in
theorem shift_eval (A B : I → R[X]) (x y : R) :
    eval x (eval (C (y-x)) (shiftQ A B)) = ∑ i, eval x (A i) * eval y (B i) := by
  simp only [shiftQ, eval_finsetSum, eval_mul,eval_C,taylor_eval]
  have e (p : R[X]) : eval x (eval (C (y-x)+X) (p.map C)) = eval y p := by
    rw [eval_map,eval₂_eq_sum, sum_def, eval_finsetSum,eval_eq_sum,sum_def]
    simp [eval_mul]
  simp_rw [e]

omit [IsDomain R] in
theorem ev_map {S : Type} [CommRing S] (φ : R →+* S) (x : R) (p : R[X]) :
    φ (eval x p) = eval (φ x) (p.map φ) := by rw [eval_map, eval₂_at_apply]

theorem pair_root (q : R[X][X]) (b : ℕ) (lo : ∀ c < b, q.coeff c = 0)
    {x y : R} (hne : y ≠ x) (h : eval x (eval (C (y-x)) q) = 0)
    (φ : R →+* R) (he : φ y = φ x) :
    eval (φ x) ((q.coeff b).map φ) = 0 := by
  obtain ⟨p,rfl⟩ := X_pow_dvd_iff.mpr lo
  simp only [eval_mul,eval_pow,eval_X,eval_C] at h
  have z := congrArg φ ((mul_eq_zero.mp h).resolve_left (pow_ne_zero b (sub_ne_zero.mpr hne)))
  rw [ev_map, map_zero] at z
  have e : (eval (C (y-x)) p).map φ = (p.coeff 0).map φ := by
    change (mapRingHom φ) _ = (mapRingHom φ) _
    rw [ev_map]; change eval ((C (y-x)).map φ) _ = _; rw [map_C,map_sub,he,sub_self,map_zero,← coeff_zero_eq_eval_zero,coeff_map]
  rw [e] at z
  have hb : (X^b*p).coeff b = p.coeff 0 := by
    have h0 := coeff_X_pow_mul p b 0
    rw [Nat.zero_add] at h0
    exact h0
  rw [hb]; exact z

#print axioms rank_test
#print axioms pair_root
#print axioms shift_coeff
#print axioms shift_eval
end
end Harborth.Even47.Cube
