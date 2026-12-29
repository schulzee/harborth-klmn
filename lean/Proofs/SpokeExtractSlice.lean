import SpokeExtractBox
import EvenStageDegrees

/-! Polynomial division by one coordinate difference. A quotient monomial
needs two input monomials on its successor antidiagonal, in opposite
directions. This retains the endpoint information for mixed weights. -/
namespace Harborth.BasePaper.Spoke.Extract
open Polynomial Finset Harborth.EvenStage.OrderOne
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}

abbrev Slice (K : Type) (n : ℕ) := Fin n → Fin n → K

def at2 (A : Slice K n) (u v : K) := ∑ i, ∑ j, A i j * u^i.val * v^j.val

def univPoly {R : Type} [CommRing R] (A : Fin n → R) : R[X] :=
  ∑ i, monomial i.val (A i)

lemma at_coeff {R : Type} [CommRing R] (A : Fin n → R) (i : Fin n) :
    (univPoly A).coeff i.val = A i := by
  rw [univPoly,finsetSum_coeff,sum_eq_single_of_mem i (mem_univ _)]
  · simp
  · intro j _ h
    simp [coeff_monomial,show j.val ≠ i.val from fun e => h (Fin.ext e)]

lemma out_coeff {R : Type} [CommRing R] (A : Fin n → R) {i} (h : n ≤ i) :
    (univPoly A).coeff i = 0 := by
  rw [univPoly,finsetSum_coeff]
  apply sum_eq_zero; intro j _
  simp [coeff_monomial,show j.val ≠ i by omega]

def poly (A : Slice K n) := univPoly fun j : Fin n => univPoly fun i : Fin n => A i j

lemma poly_coeff (A : Slice K n) (i j : Fin n) :
    ((poly A).coeff j.val).coeff i.val = A i j := by
  unfold poly; rw [at_coeff,at_coeff]

lemma poly_hit {A : Slice K n} {i j : ℕ} (h : ((poly A).coeff j).coeff i ≠ 0) :
    ∃ u v : Fin n, u.val = i ∧ v.val = j ∧ A u v ≠ 0 := by
  have hj : j < n := by
    by_contra! b
    unfold poly at h
    rw [out_coeff _ b,coeff_zero] at h
    exact h rfl
  let v : Fin n := ⟨j,hj⟩
  have hi : i < n := by
    by_contra! b
    apply h
    unfold poly
    rw [at_coeff _ v,out_coeff _ b]
  exact ⟨⟨i,hi⟩,v,rfl,rfl,fun e => h ((poly_coeff A ⟨i,hi⟩ v).trans e)⟩

lemma poly_eval (A : Slice K n) (u v : K) : ((poly A).eval (C v)).eval u = at2 A u v := by
  simp only [poly,univPoly,eval_finsetSum,eval_monomial,eval_mul,eval_pow,eval_C,sum_mul,at2]
  rw [sum_comm]

lemma diagonal (A : Slice K n) {x : Fin m → K} (hx : Function.Injective x) (hm : 0 < m)
    (cap : ∀ i j, A i j ≠ 0 → i.val+j.val < m) (z : ∀ i, at2 A (x i) (x i) = 0) :
    (poly A).eval X = 0 := by
  have e : (poly A).eval X = ∑ i, ∑ j, C (A i j)*X^(i.val+j.val) := by
    simp only [poly,univPoly,eval_finsetSum,eval_monomial,sum_mul]
    simp only [pow_add,
      ← C_mul_X_pow_eq_monomial,mul_assoc]
    rw [sum_comm]
  rw [e]
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
  · intro i
    simpa only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,pow_add,at2,mul_assoc] using z i
  rw [Fintype.card_fin]
  refine lt_of_le_of_lt ?_ (show m-1 < m by omega)
  apply natDegree_sum_le_of_forall_le; intro i _
  apply natDegree_sum_le_of_forall_le; intro j _
  by_cases b : A i j = 0
  · simp [b]
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by have := cap i j b; omega))

def Step (A : Slice K (n+1)) (B : Slice K n) := poly A = (X - C X) * poly B

lemma witnesses {A : Slice K (n+1)} {P : K[X][X]} (eq : poly A = (X - C X)*P)
    {i j : ℕ} (nz : (P.coeff j).coeff i ≠ 0) :
    (∃ u v, i+1 ≤ u.val ∧ u.val+v.val = i+j+1 ∧ A u v ≠ 0) ∧
    (∃ u v, j+1 ≤ v.val ∧ u.val+v.val = i+j+1 ∧ A u v ≠ 0) := by
  have e : DivStep (d:=0) (fun _ _ => poly A) (fun _ _ => P) := fun _ _ => eq
  obtain ⟨r,s,hr,h,z⟩ := e.witness_s 0 0 i j nz
  obtain ⟨u,v,rfl,rfl,ne⟩ := poly_hit (A:=A) (i:=r) (j:=s) z
  obtain ⟨r,s,hs,h',z'⟩ := e.witness_y 0 0 i j nz
  obtain ⟨u',v',rfl,rfl,ne'⟩ := poly_hit (A:=A) (i:=r) (j:=s) z'
  exact ⟨⟨u,v,hr,h,ne⟩,⟨u',v',hs,h',ne'⟩⟩

lemma divide (A : Slice K (n+1)) {x : Fin m → K} (hx : Function.Injective x) (hm : 0 < m)
    (cap : ∀ i j, A i j ≠ 0 → i.val+j.val < m) (z : ∀ i, at2 A (x i) (x i) = 0) :
    ∃ B : Slice K n, Step A B := by
  obtain ⟨P,e⟩ := dvd_iff_isRoot.mpr (show (poly A).IsRoot X from diagonal A hx hm cap z)
  let B : Slice K n := fun i j => (P.coeff j).coeff i
  suffices t : poly B = P from ⟨B,by rw [Step,t,e]⟩
  ext j i
  by_cases b : i < n ∧ j < n
  · exact poly_coeff B ⟨i,b.1⟩ ⟨j,b.2⟩
  have q : ((poly B).coeff j).coeff i = 0 := by
    by_contra nz
    obtain ⟨u,v,rfl,rfl,_⟩ := poly_hit nz
    omega
  rw [q]
  by_contra ne
  obtain ⟨⟨u,v,h,_,_⟩,⟨r,s,l,_,_⟩⟩ := witnesses e (Ne.symm ne)
  omega

lemma Step.eval [CharP K 2] {A : Slice K (n+1)} {B : Slice K n} (eq : Step A B) (u v : K) :
    at2 A u v = (u+v)*at2 B u v := by
  rw [←poly_eval,←poly_eval,eq]
  simp [sub_eq_add_neg,CharTwo.neg_eq,add_comm]

#print axioms divide
end
end Harborth.BasePaper.Spoke.Extract
