import NineWeight
import TenDefs
namespace Harborth.EvenStage.Nine
open Harborth.Paper1 Harborth.Paper2 Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {m : ℕ}
set_option maxHeartbeats 1600000
open Harborth.BasePaper.Spoke.Seven
variable [CharP K 2]

lemma weight_separate {u : Fin 9 → K} (hu : Function.Injective u) (ind : SixColumn.Independent u)
    (T : Finset (Fin 9)) (r : Fin 9 → K) (eq : ∑ i, lagrangeWeight u i ^ 2 * (weightPoly u T).eval (u i) * r i ^ 2 = 0) :
    ∀ i ∉ T, r i = 0 := by
  intro i hi
  obtain ⟨δ,hδ⟩ := ind (fun j => if j = i then 1 else 0)
  have nw := lagrangeWeight_ne_zero hu i
  have nt := weightPoly_partial ind T i hi δ hδ
  have e := congrArg δ eq
  simp only [map_sum,map_zero,δ.leibniz,deriv_square,mul_zero,zero_add,add_zero,smul_eq_mul] at e
  rw [sum_eq_single_of_mem i (mem_univ _)] at e
  · simpa [nw,nt] using e
  intro j _ ne
  rw [weightPoly_const T j δ (by simp [hδ,ne]) (fun k hk =>
    by simp [hδ,show k ≠ i from fun z => hi (z ▸ hk)]),mul_zero,mul_zero]


variable {D : Data K 9 10}

lemma weight_fixed (T : Finset (Fin 9)) (δ : Velocity K) (h : ∀ i, δ (D.x i) = 0)
    (a : Fin 9) (z : K) :
    δ (lagrangeWeight D.x a ^ 2 * (weightPoly D.x T).eval (D.x a) * z) =
      lagrangeWeight D.x a ^ 2 * (weightPoly D.x T).eval (D.x a) * δ z := by
  rw [δ.leibniz,δ.leibniz,deriv_square,weightPoly_const _ _ _ (h a) (fun j _ => h j)]
  simp

lemma kill_HH (r : Fin 9) (t : Fin 10) (T : Finset (Fin 9)) (H : K → K → K → K)
    {p q : ℕ} (B : Axis D.u D.x p q) (hp : p < 4) :
    B.D (Ten.HH D r t (fun s v y => (weightPoly D.x T).eval y * H s v y ^ 2)) = 0 := by
  have b (i) : B.D (lagrangeWeight D.u i) = 0 := by
    rw [EvenScalar.d_weight D.hu (show 2*p ≤ 10 by omega) B.D
      (by simpa only [lagWt_eq_lagrangeWeight] using B.even),if_neg (by omega),Nat.cast_mul,
      CharP.cast_eq_zero K 2]
    simp
  simp only [Ten.HH,map_sum]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
  cases Ten.hmask D r t i k j <;>
    simp [B.D.leibniz,show (2 : K) = 0 by simpa using CharP.cast_eq_zero K 2,b,EvenScalar.d_const D.hx B.D B.offD,
      weightPoly_const T j B.D (B.offD j) (fun i _ => B.offD i)]

theorem weighted_zero (ind : D.JointIndependent) (r : Fin 9) (t : Fin 10) (T : Finset (Fin 9))
    (R : Fin 9 → Tournament (Fin 10)) (Q : Fin 9 → Tri K 10) (H : K → K → K → K)
    (hq : ∀ a ∉ T, Tri.Sym (Q a) ∧ Tri.Width 4 (Q a))
    (eq : ∑ a, lagrangeWeight D.x a ^ 2 * (weightPoly D.x T).eval (D.x a) *
      localSq D.u (R a) (Q a) =
      Ten.HH D r t (fun s v y => (weightPoly D.x T).eval y * H s v y ^ 2)) :
    ∀ a ∉ T, Q a = 0 := by
  have ix : SixColumn.Independent D.x := by
    intro v
    obtain ⟨δ,h,_⟩ := ind v 0
    exact ⟨δ,h⟩
  intro a ha
  apply quotient_zero D.hu (joint_columns ind) (R a) (hq a ha).1 (hq a ha).2 (by decide)
  intro p q hp hq
  obtain ⟨A⟩ := joint_axis ind p q
  have e := congrArg (fun z => A.E (A.D z)) eq
  simp only [map_sum,weight_fixed (D:=D) T A.D A.offD,weight_fixed (D:=D) T A.E A.offE,
    ordered (D:=D) A (by omega) (by omega),kill_HH r t T H A hp,map_zero] at e
  exact weight_separate D.hx ix T (fun i => localResponse D.u (R i) (Q i) p q) e a ha

#print axioms weighted_zero
end
end Harborth.EvenStage.Nine

