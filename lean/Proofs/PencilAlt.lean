import PencilMatrix
namespace Harborth.BasePaper.Pencil
open Harborth.Upper
noncomputable section
variable {K : Type} [Field K] {d p : ℕ}

/-- Symmetric hollow coefficient matrix in characteristic two. -/
def hollow (K : Type) [Field K] (d : ℕ) : (AltIndex d → K) →ₗ[K] Tensor K d where
  toFun f := Matrix.of fun i j =>
    (if h : i.val < j.val then f ⟨j,⟨i.val,h⟩⟩ else 0) +
    (if h : j.val < i.val then f ⟨i,⟨j.val,h⟩⟩ else 0)
  map_add' := by
    intro x y
    ext i j
    simp only [Matrix.of_apply,Matrix.add_apply,Pi.add_apply]; split_ifs <;> ring
  map_smul' := by
    intro c x
    ext i j
    simp only [Matrix.of_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split_ifs <;> ring

lemma hollow_symm (f : AltIndex d → K) (i j) : hollow K d f i j = hollow K d f j i := by
  simp [hollow,add_comm]

def pairing (z : Tensor K d) (x y : Fin d → K) :=
  ∑ i, ∑ j, z i j * (x i * y j)

lemma pair_swap (z : Tensor K d) (x y) : pairing z.transpose y x = pairing z x y := by
  unfold pairing
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    simp [mul_comm]

lemma pair_symm (f : AltIndex d → K) (x y) : pairing (hollow K d f) y x =
    pairing (hollow K d f) x y := by
  conv => lhs; rw [← pair_swap]
  have e : (hollow K d f).transpose = hollow K d f := by
    ext i j; exact hollow_symm _ _ _
  rw [e]

lemma pair_add (u v : Tensor K d) (x y) :
    pairing (u+v) x y = pairing u x y + pairing v x y := by
  simp [pairing,add_mul,Finset.sum_add_distrib]
lemma pair_smul (c : K) (u : Tensor K d) (x y) :
    pairing (c • u) x y = c * pairing u x y := by
  simp [pairing,Finset.mul_sum,mul_assoc]

variable [CharP K 2]

omit [CharP K 2] in
lemma hollow_diag (f : AltIndex d → K) (i) : hollow K d f i i = 0 := by simp [hollow]

lemma pair_J (z : Tensor K d) (x y) :
    pairing (hollow K d (symmMap K d z)) x y = pairing z x y + pairing z y x := by
  have e : hollow K d (symmMap K d z) = z + z.transpose := by
    ext i j
    rcases lt_trichotomy i j with l|l|l
    · simp [hollow,symmMap,l,l.not_gt]
    · obtain rfl := l
      simp [hollow,CharTwo.add_self_eq_zero]
    · simp [hollow,symmMap,l,l.not_gt,add_comm]
  rw [e,pair_add,pair_swap]

lemma pair_diag (f : AltIndex d → K) (x) : pairing (hollow K d f) x x = 0 := by
  obtain ⟨z,rfl⟩ := symmSurj f
  rw [pair_J,CharTwo.add_self_eq_zero]

/-- A single vertex restriction is a matrix with one nonzero entry
per column: each monomial becomes a scalar times a power of the local node. -/
structure Restriction (K : Type) (d p : ℕ) where
  idx : Fin d → Fin p
  factor : Fin d → K

variable (R : Restriction K d p)
omit [CharP K 2] in
def push : Tensor K d →ₗ[K] Tensor K p where
  toFun z := Matrix.of fun a b => ∑ i, ∑ j,
    if R.idx i = a ∧ R.idx j = b then z i j * (R.factor i * R.factor j) else 0
  map_add' := by
    intro u v
    ext i j
    simp [add_mul,ite_add_zero,Finset.sum_add_distrib]
  map_smul' := by
    intro c u
    ext i j
    simp [Finset.mul_sum,mul_ite,mul_assoc]

omit [CharP K 2] in
lemma push_eq (z : Tensor K d) (x y) :
    pairing (push R z) x y =
      pairing z (fun i => R.factor i * x (R.idx i)) (fun j => R.factor j * y (R.idx j)) := by
  simp only [pairing,push,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,Finset.sum_mul,
    ite_mul,zero_mul]
  simp only [ite_and]
  simp_rw [show ∀ (a : Fin p), (∑ b, ∑ i, ∑ j,
      if R.idx i = a then if R.idx j = b then z i j * (R.factor i * R.factor j) * (x a * y b) else 0 else 0) =
      ∑ i, ∑ j, if R.idx i = a then z i j * (R.factor i * R.factor j) * (x a * y (R.idx j)) else 0 by
    intro a
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : R.idx i = a <;> simp [e]]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp; ring
def half (K : Type) [Field K] (d : ℕ) : (AltIndex d → K) →ₗ[K] Tensor K d where
  toFun f := Matrix.of fun i j => if h : i.val < j.val then f ⟨j,⟨i.val,h⟩⟩ else 0
  map_add' := by
    intro x y; ext i j
    simp only [Matrix.of_apply,Matrix.add_apply,Pi.add_apply]; split <;> simp
  map_smul' := by
    intro c x; ext i j
    simp only [Matrix.of_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split <;> simp

omit [CharP K 2] in
lemma half_inv (f : AltIndex d → K) : symmMap K d (half K d f) = f := by
  funext x; obtain ⟨j,i⟩ := x
  simp only [symmMap,half,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,
    dif_pos i.isLt,dif_neg (not_lt.mpr i.isLt.le),add_zero]

def resAlt : (AltIndex d → K) →ₗ[K] (AltIndex p → K) :=
  (symmMap K p).comp ((push R).comp (half K d))

lemma resAlt_eq (f : AltIndex d → K) (x y) :
    pairing (hollow K p (resAlt R f)) x y =
    pairing (hollow K d f) (fun i => R.factor i * x (R.idx i)) (fun i => R.factor i * y (R.idx i)) := by
  unfold resAlt
  rw [LinearMap.comp_apply,LinearMap.comp_apply,pair_J,push_eq,push_eq,← pair_J,half_inv]

#print axioms pair_J
#print axioms resAlt_eq
end
end Harborth.BasePaper.Pencil
