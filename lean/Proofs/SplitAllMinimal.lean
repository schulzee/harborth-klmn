import SplitAllAdjugate
namespace Harborth.SplitAll.Trace
open Harborth.EvenStage.OrderOne.Shift Module Polynomial Matrix Finset
noncomputable section
variable {K I J : Type} [Field K] [Fintype I] [Fintype J] {r : ℕ}
set_option maxHeartbeats 2200000

omit [Fintype I] [Fintype J] in
lemma swap_det (A : Matrix J I K[X]) (u : Fin r → J) (v : Fin r → I) (j : J) (i : Fin r) :
    (A.submatrix id v * (A.submatrix u v).adjugate) j i =
      (A.submatrix (Function.update u i j) v).det := by
  have m : A.submatrix (Function.update u i j) v =
      (A.submatrix u v).updateRow i (A.submatrix id v j) := by
    ext a b
    by_cases e : a = i
    · subst a; simp
    simp [e]
  rw [m,← cramer_transpose_apply,cramer_eq_adjugate_mulVec,← adjugate_transpose]
  simp only [mulVec,dotProduct,mul_apply,transpose_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem minimal (A : Matrix J I K[X]) :
    ∃ (R : Matrix I J K[X]) (k : ℕ) (p : K[X]),
      p.coeff 0 ≠ 0 ∧ A * R * A = (X^k*p) • A ∧
      ∀ j l, (X : K[X])^k ∣ (A * R) j l := by
  classical
  obtain ⟨r,u₀,v,_,_,nz,Z,eq⟩ := minor (A.map inc)
  let δ := fun u : Fin r → J => (A.submatrix u v).det
  have exists_m : ∃ k : ℕ, ∃ u, δ u ≠ 0 ∧ (δ u).rootMultiplicity 0 = k := by
    refine ⟨_,u₀,?_,rfl⟩
    intro z
    apply nz
    change (inc.mapMatrix (A.submatrix u₀ v)).det = 0
    unfold δ at z
    rw [← RingHom.map_det,z,map_zero]
  let k := Nat.find exists_m
  obtain ⟨u,ne,ku⟩ := Nat.find_spec exists_m
  obtain ⟨p,fac,nd⟩ := (δ u).exists_eq_pow_rootMultiplicity_mul_and_not_dvd ne 0
  simp only [map_zero,sub_zero,ku] at fac nd
  have dv (t) : (X : K[X])^k ∣ δ t := by
    by_cases z : δ t = 0
    · rw [z];exact dvd_zero _
    have le : k ≤ (δ t).rootMultiplicity 0 := Nat.find_min' exists_m ⟨t,z,rfl⟩
    obtain ⟨h,e,_⟩ := (δ t).exists_eq_pow_rootMultiplicity_mul_and_not_dvd z 0
    simp only [map_zero,sub_zero] at e
    exact (pow_dvd_pow X le).trans ⟨h,e⟩
  let P : Matrix (Fin r) J K[X] := Matrix.of fun i j => if u i = j then 1 else 0
  let Q : Matrix I (Fin r) K[X] := Matrix.of fun i j => if v j = i then 1 else 0
  have hP : P * A = A.submatrix u id := by ext i j;simp [P,Matrix.mul_apply]
  have hQ : A * Q = A.submatrix id v := by ext i j;simp [Q,Matrix.mul_apply]
  refine ⟨Q * (A.submatrix u v).adjugate * P,k,p,fun z => nd (X_dvd_iff.mpr z),?_,?_⟩
  swap
  · intro j l
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hQ,Matrix.mul_apply]
    apply Finset.dvd_sum
    intro i _
    rw [swap_det]
    exact dvd_mul_of_dvd_left (dv _) _
  change δ u = X^k*p at fac
  rw [← fac]
  unfold δ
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

#print axioms minimal
end
end Harborth.SplitAll.Trace
