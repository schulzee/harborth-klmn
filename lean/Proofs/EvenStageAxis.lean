import DetectorGeneric

/-! Card 202, Lemma 5. The two derivatives on one axis, including the
even endpoint, and the construction on the joint rational function field. -/
namespace Harborth.EvenStage
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] {m n k l : ℕ} {x : Fin m → K} {u : Fin n → K}

def factor (x : Fin m → K) (i j : Fin m) := lagWt x i * lagWt x j * x i
def powerWeight (x : Fin m → K) (i j : Fin m) (k l : ℕ) :=
  lagWt x i * lagWt x j * x i ^ k * x j ^ l

structure Axis (x : Fin m → K) (u : Fin n → K) (k l : ℕ) where
  D : Velocity K
  E : Velocity K
  even : ∀ i, D (x i) = lagWt x i * x i ^ (2*k)
  odd : ∀ i, E (x i) = lagWt x i * x i ^ (2*l+1)
  offD : ∀ i, D (u i) = 0
  offE : ∀ i, E (u i) = 0

lemma factor_constant (D : Velocity K) (h : ∀ i, D (u i) = 0) (i j : Fin n) :
    D (factor u i j) = 0 := by
  have weight (t : Fin n) : D (lagWt u t) = 0 := by
    rw [lagWt_eq_lagrangeWeight,lagrangeWeight,D.leibniz_inv]
    have aux (F : Finset (Fin n)) : D (∏ r ∈ F, (u t - u r)) = 0 := by
      induction F using Finset.induction_on with
      | empty => simp
      | @insert a s ne ih => rw [Finset.prod_insert ne,D.leibniz,ih,map_sub,h,h]; simp
    rw [aux,smul_zero]
  rw [factor,D.leibniz,D.leibniz,h,weight,weight]
  simp

variable [CharP K 2]

lemma deriv_square (D : Velocity K) (v : K) : D (v^2) = 0 := by
  rw [sq,D.leibniz,char2_add_self]

lemma Axis.eval (A : Axis x u k l) (hx : Function.Injective x) (hk : 2*k ≤ m)
    (hl : 2*l+1 < m) (i j : Fin m) :
    A.E (A.D (factor x i j)) = (powerWeight x i j k l)^2 := by
  have dz (p) : A.D (lagWt x p) = (if 2*k=m then 1 else 0 : K) * lagWt x p := by
    rw [weight_derivative hx hk A.D A.even,Nat.cast_mul,CharP.cast_eq_zero K 2,
      zero_mul,zero_mul,zero_mul,zero_add]
  have pair : A.D (lagWt x i * lagWt x j) = 0 := by
    rw [A.D.leibniz,dz,dz,smul_eq_mul,smul_eq_mul]
    rw [show lagWt x i * ((if 2*k=m then 1 else 0 : K) * lagWt x j) =
      lagWt x j * ((if 2*k=m then 1 else 0 : K) * lagWt x i) by ring,char2_add_self]
  have first : A.D (factor x i j) = lagWt x j * (lagWt x i * x i^k)^2 := by
    rw [factor,A.D.leibniz,A.even,pair,mul_comm 2 k,pow_mul,smul_eq_mul,smul_zero]
    ring
  rw [first,A.E.leibniz,deriv_square,weight_derivative hx hl.le A.E A.odd,
    Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero K 2,Nat.cast_one,zero_mul,zero_add,
    Nat.add_sub_cancel,if_neg hl.ne,mul_comm 2 l,pow_mul,smul_zero,smul_eq_mul]
  unfold powerWeight
  ring

lemma Axis.with_factor (A : Axis x u k l) (hx : Function.Injective x) (hk : 2*k ≤ m)
    (hl : 2*l+1 < m) (i j : Fin m) (p q : Fin n) (y : K) :
    A.E (A.D (factor x i j * factor u p q * y^2)) =
      factor u p q * (powerWeight x i j k l * y)^2 := by
  rw [A.D.leibniz,deriv_square,smul_zero,zero_add,A.D.leibniz,
    factor_constant A.D A.offD,smul_zero,zero_add,smul_eq_mul,smul_eq_mul,
    A.E.leibniz,deriv_square,A.E.leibniz,factor_constant A.E A.offE,
    A.eval hx hk hl,smul_zero,smul_zero,add_zero,add_zero,smul_eq_mul,smul_eq_mul]
  ring

def rows (m n : ℕ) (i : Fin m) := genNodes (m+n) (ZMod 2) (Fin.castAdd n i)
def cols (m n : ℕ) (i : Fin n) := genNodes (m+n) (ZMod 2) (Fin.natAdd m i)

def genericAxes (m n k l p q : ℕ) :
    Axis (rows m n) (cols m n) k l × Axis (cols m n) (rows m n) p q := by
  let F := GenField (m+n) (ZMod 2)
  have existsD (v : Fin m → F) (w : Fin n → F) :
      ∃ D : Velocity F, (∀ i, D (rows m n i) = v i) ∧ (∀ i, D (cols m n i) = w i) := by
    obtain ⟨D,h⟩ := generic_velocity (n := m+n) (Fin.addCases v w)
    exact ⟨D,fun i => by simp [rows,h],fun i => by simp [cols,h]⟩
  let V (a : ℕ) (i : Fin m) := lagWt (rows m n) i * rows m n i ^ a
  let W (a : ℕ) (i : Fin n) := lagWt (cols m n) i * cols m n i ^ a
  let R (a : ℕ) := existsD (V a) 0
  let C (a : ℕ) := existsD 0 (W a)
  exact ⟨⟨(R (2*k)).choose,(R (2*l+1)).choose,(R _).choose_spec.1,(R _).choose_spec.1,
      (R _).choose_spec.2,(R _).choose_spec.2⟩,
    ⟨(C (2*p)).choose,(C (2*q+1)).choose,(C _).choose_spec.2,(C _).choose_spec.2,
      (C _).choose_spec.1,(C _).choose_spec.1⟩⟩

#print axioms genericAxes
#print axioms Axis.with_factor
end
end Harborth.EvenStage

