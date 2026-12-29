import SevenDivideDetector
import SevenTraceDefs
import SevenFirstDefs

namespace Harborth.BasePaper.Spoke.Seven
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Harborth.SixColumn Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {m n p q : ℕ} {D : Data K m n}
set_option maxHeartbeats 1800000

omit [CharP K 2] in
lemma joint_columns (ind : D.JointIndependent) : Independent D.u := by
  intro w
  obtain ⟨δ,_,h⟩ := ind 0 w
  exact ⟨δ,h⟩

omit [CharP K 2] in
lemma joint_axis (ind : D.JointIndependent) (p q : ℕ) : Nonempty (Axis D.u D.x p q) := by
  obtain ⟨δ,hx,hu⟩ := ind 0 (fun i => lagWt D.u i * D.u i ^ (2*p))
  obtain ⟨ε,hx',hu'⟩ := ind 0 (fun i => lagWt D.u i * D.u i ^ (2*q+1))
  exact ⟨δ,ε,hu,hu',hx,hx'⟩

lemma separate (ind : D.JointIndependent) (r : Fin m → K)
    (z : ∑ a, lagWt D.x a ^ 2 * (D.x a)⁻¹ * r a ^ 2 = 0) : ∀ a, r a = 0 := by
  intro a
  obtain ⟨δ,h,_⟩ := ind (fun i => if i = a then 1 else 0) 0
  have nz : D.x a ≠ 0 := by
    intro e
    have h' := h a
    simp [e] at h'
  have nw : lagWt D.x a ≠ 0 := by
    rw [lagWt_eq_lagrangeWeight]
    exact lagrangeWeight_ne_zero D.hx a
  have e := congrArg δ z
  simp only [map_sum,map_zero,δ.leibniz,deriv_square,
    δ.leibniz_inv,h,smul_eq_mul] at e
  rw [sum_eq_single_of_mem a (mem_univ _)] at e
  · simpa [nz,nw] using e
  · intro b _ ne
    simp [ne]

def localSq (u : Fin n → K) (T : Tournament (Fin n)) (Q : Tri K n) :=
  ∑ i, ∑ j, tourEntry (K:=K) (T.adj i j) * lagWt u i * lagWt u j * u i *
    ((u i+u j) * Tri.value Q (u i) (u j)) ^ 2

def localResponse (u : Fin n → K) (T : Tournament (Fin n)) (Q : Tri K n) (p q : ℕ) :=
  evenResponse u (entry K T) (fun i j => Tri.value Q (u i) (u j)) p q

lemma ordered (A : Axis D.u D.x p q) (hp : 2*p ≤ n) (hq : 2*q+1 < n)
    (T : Tournament (Fin n)) (Q : Tri K n) :
    A.E (A.D (localSq D.u T Q)) = localResponse D.u T Q p q ^ 2 := by
  simp only [localSq,map_sum,localResponse,evenResponse,SixColumn.response,MM,M,mul_sum,sum_mul,
    CharTwo.sum_sq]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  let B := (D.u i + D.u j) * Tri.value Q (D.u i) (D.u j)
  rw [show tourEntry (K:=K) (T.adj i j) * lagWt D.u i * lagWt D.u j * D.u i * B^2 =
    factor D.u i j * (entry K T i j * B)^2 by
      rw [mul_pow (entry K T i j),(entry_tour (K:=K) T).1]; unfold factor entry; ring,
    A.D.leibniz,deriv_square,smul_zero,zero_add,smul_eq_mul,A.E.leibniz,deriv_square,
    smul_zero,add_zero,smul_eq_mul,A.eval D.hu hp hq]
  simp only [B,powerWeight,lagWt_eq_lagrangeWeight,SixColumn.wt]
  ring

lemma inv_factor (δ : Velocity K) (h : ∀ i, δ (D.x i) = 0) (a : Fin m) (z : K) :
    δ (lagWt D.x a ^ 2 * (D.x a)⁻¹ * z) = lagWt D.x a ^ 2 * (D.x a)⁻¹ * δ z := by
  rw [δ.leibniz,δ.leibniz,deriv_square,δ.leibniz_inv,h]
  simp

theorem lift_zero (ind : D.JointIndependent) (T : Fin m → Tournament (Fin n))
    (Q : Fin m → Tri K n) {b : ℕ} (small : 2*b ≤ n)
    (sym : ∀ a, Tri.Sym (Q a)) (cap : ∀ a, Tri.Width b (Q a))
    (rhs : K) (kill : ∀ p q, p < b → q < b → ∀ A : Axis D.u D.x p q, A.D rhs = 0)
    (eq : ∑ a, lagWt D.x a ^ 2 * (D.x a)⁻¹ * localSq D.u (T a) (Q a) = rhs) :
    Q = 0 := by
  funext a
  apply quotient_zero D.hu (joint_columns ind) (T a) (sym a) (cap a) small
  intro p q hp hq
  obtain ⟨A⟩ := joint_axis ind p q
  have e := congrArg (fun z => A.E (A.D z)) eq
  simp only [map_sum,inv_factor (D:=D) A.D A.offD,inv_factor (D:=D) A.E A.offE,
    ordered (D:=D) A (by omega) (by omega),kill p q hp hq A,map_zero] at e
  exact separate ind (fun i => localResponse D.u (T i) (Q i) p q) e a


variable {d : ℕ} {E : Data K 7 (2*d)}
lemma HH_kill (A : Horiz K d) (bits : ∀ i j k, A i j k ^ 2 = A i j k)
    (P : K → K → K) (B : Axis E.u E.x p q) (hp : p < d) :
    B.D (HH E A (fun s v => s * P s v ^ 2)) = 0 := by
  have a (i j k) : B.D (A i j k) = 0 := by
    exact (congrArg B.D (bits i j k)).symm.trans (deriv_square _ _)
  have b (i) : B.D (lagrangeWeight E.u i) = 0 := by
    rw [EvenScalar.d_weight E.hu (show 2*p ≤ 2*d by omega) B.D
      (by simpa only [lagWt_eq_lagrangeWeight] using B.even),if_neg (by omega),Nat.cast_mul,
      CharP.cast_eq_zero K 2]
    simp
  simp only [HH,LinearMap.coe_mk,AddHom.coe_mk,map_sum]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
  simp only [B.D.leibniz,deriv_square,a,b,EvenScalar.d_const E.hx B.D B.offD,B.offD,
    smul_zero,add_zero]

theorem first_zero (ind : E.JointIndependent) {T : Fin 7 → Tournament (Fin (2*d))}
    {A : Horiz K d} (bits : ∀ i j k, A i j k ^ 2 = A i j k)
    {J : Func K} {P : K → K → K} (first : First E T A J P) :
    ∀ i u v, J u (E.x i) v (E.x i) = 0 := by
  obtain ⟨Q,hQ,eq⟩ := first
  have z := lift_zero ind T Q (b:=d-1) (by omega) (fun i => (hQ i).1)
    (fun i => (hQ i).2.2.1) _ (fun _ _ hp _ B => HH_kill A bits P B (by omega)) eq
  intro i u v
  rw [(hQ i).2.2.2,z]
  simp [Tri.value]

#print axioms first_zero
end
end Harborth.BasePaper.Spoke.Seven
