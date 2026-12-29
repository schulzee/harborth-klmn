import SplitAllMinor
namespace Harborth.SplitAll.Trace
open Harborth.EvenStage.OrderOne.Shift Module Polynomial Matrix Finset
noncomputable section
variable {K I J : Type} [Field K] [Fintype I] [Fintype J] {r : ℕ}
set_option maxHeartbeats 2200000

omit [Fintype I] [Fintype J] in
lemma adj_retract {F : Type} [CommRing F] (A : Matrix J I F)
    (u : Fin r → J) (v : Fin r → I) (Z : Matrix (Fin r) I F)
    (eq : A.submatrix id v * Z = A) :
    A.submatrix id v * (A.submatrix u v).adjugate * A.submatrix u id =
      (A.submatrix u v).det • A := by
  have e : A.submatrix u id = A.submatrix u v * Z := by
    ext i j
    exact congrArg (fun Q => Q (u i) j) eq.symm
  rw [e,Matrix.mul_assoc,← Matrix.mul_assoc (A.submatrix u v).adjugate,
    Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,eq]

lemma retract (A : Matrix J I K[X]) (u : Fin r → J) (v : Fin r → I)
    (Z : Matrix (Fin r) I (Fr K)) (eq : (A.map inc).submatrix id v * Z = A.map inc) :
    ∃ R : Matrix I J K[X], A * R * A = (A.submatrix u v).det • A := by
  classical
  let P : Matrix (Fin r) J K[X] := Matrix.of fun i j => if u i = j then 1 else 0
  let Q : Matrix I (Fin r) K[X] := Matrix.of fun i j => if v j = i then 1 else 0
  have hP : P * A = A.submatrix u id := by ext i j;simp [P,Matrix.mul_apply]
  have hQ : A * Q = A.submatrix id v := by ext i j;simp [Q,Matrix.mul_apply]
  refine ⟨Q * (A.submatrix u v).adjugate * P,?_⟩
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hQ,Matrix.mul_assoc _ P A,hP]
  have e := adj_retract (A.map inc) u v Z eq
  have h : (A.submatrix id v * (A.submatrix u v).adjugate * A.submatrix u id).map inc =
      ((A.submatrix u v).det • A).map inc := by
    have he : ((A.submatrix u v).det • A).map inc = inc (A.submatrix u v).det • A.map inc := by
      ext i j; simp [map_mul]
    rw [Matrix.map_mul,Matrix.map_mul,he]
    change (A.map inc).submatrix id v * inc.mapMatrix (A.submatrix u v).adjugate * (A.map inc).submatrix u id = inc (A.submatrix u v).det • A.map inc
    rw [RingHom.map_adjugate,RingHom.map_det]
    exact e
  apply Matrix.ext; intro i j
  exact inc_inj (congrArg (fun M => M i j) h)

omit [Fintype J] in
lemma degree (A : Matrix J I K[X]) (u : Fin r → J) (v : Fin r → I) (iv : Function.Injective v)
    (d : I → ℕ) (bd : ∀ j i, (A j i).natDegree ≤ d i) :
    (A.submatrix u v).det.natDegree ≤ ∑ i, d i := by
  classical
  rw [det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have s : (∑ i, d (v i)) ≤ ∑ i, d i := by
    rw [← Finset.sum_image iv.injOn]
    exact Finset.sum_le_sum_of_subset (subset_univ _)
  have z := natDegree_prod_le (univ : Finset (Fin r)) (fun i => A (u (σ i)) (v i))
  have le := z.trans ((sum_le_sum (fun i _ => bd (u (σ i)) (v i))).trans s)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with sg|sg
  · rw [sg,one_smul];exact le
  rw [sg,Units.neg_smul,one_smul,natDegree_neg];exact le

theorem precision (A : Matrix J I K[X]) (d : I → ℕ) (bd : ∀ j i, (A j i).natDegree ≤ d i)
    (x : I → K) : finiteTest A (∑ i, d i) x ↔ x ∈ red (solutions A) := by
  classical
  obtain ⟨r,u,v,_,iv,nz,Z,eq⟩ := minor (A.map inc)
  obtain ⟨R,h⟩ := retract A u v Z eq
  refine (finite_iff A x).trans (correct A R _ h ?_ x)
  intro dv
  have ne : (A.submatrix u v).det ≠ 0 := by
    intro z
    apply nz
    change (inc.mapMatrix (A.submatrix u v)).det = 0
    rw [← RingHom.map_det,z,map_zero]
  have lo := natDegree_le_of_dvd dv ne
  rw [natDegree_X_pow] at lo
  have := degree A u v iv d bd
  omega
#print axioms precision
end
end Harborth.SplitAll.Trace
