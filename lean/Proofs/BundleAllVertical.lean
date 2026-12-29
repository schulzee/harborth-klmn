import BundleAllBracket

/-! #129 §5.2 (24) and (25). At stage zero the recurrence for the
weighted moments eliminates the need for an expansion at infinity. -/
namespace Harborth.EvenStage.BundleAll
open Harborth.Paper1 Harborth.Paper2 OrderOne.Shift
open Harborth.EvenScalar (Grid)
open Harborth.EvenScalar.Grid.Vertical
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d m n L : ℕ}
namespace Vertical
variable (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (c : Fin (2*d))
    (A : Array4 K m n) (cap : EndCols a d L A) (cond : Conditions D r c L (value A))
    (G : Grid K (2*d) (2*a+1)) (hs : G.s = D.u) (hu : G.u = D.x) (ind : Independent G)
include cap cond hs hu ind

theorem box (p q k l : ℕ) (hp : p+2 ≤ d) (hq : q < d) (hk : k < a) (hl : k+l ≤ 2*a) :
    bracket G (mask D r c) (Q D A k) p l q = 0 := by
  by_cases small : k+L < a
  · have z : Q D A k = 0 := by
      funext u y v
      simp [Q,w_zero D A cap (k:=k+1) (by omega),w_zero D A cap (k:=k) (by omega)]
    simp [z,bracket,Harborth.EvenScalar.Grid.H]
  by_cases low : a-k ≤ 1
  · rw [bracket_q D r c A G hs hu cap _ _ _ _ hp]
    exact test_key D r c A cond 1 p q k l (by omega) (by omega) (by omega) (by omega) (by omega)
  have bin : Binary (mask D r c) := by
    intro i j b
    simp only [mask,CharTwo.sub_eq_add,CharTwo.add_sq,Data.matrix]
    split_ifs <;> simp
  apply Harborth.EvenScalar.Grid.Vertical.extend G _ ind bin (c:=a-k) (by omega)
    (q_box D A cap (by omega)) _ hp (by omega) hq
  intro x y z hx hy hz
  rw [bracket_q D r c A G hs hu cap _ _ _ _ (by omega)]
  exact test_key D r c A cond (a-k-1) x z k y (by omega) (by omega)
    (by omega) (by omega) (by omega)

theorem tests (p q k l : ℕ) (hp : p+2 ≤ d) (hq : q < d) (hk : k ≤ a) (hl : k+l ≤ 2*a) :
    test D r c A p q k l = 0 := by
  induction k generalizing l with
  | zero =>
    rw [← bracket_eq D r c A G hs hu cap _ _ _ _ hp]
    have e : W D A 0 = 0 := by
      funext u y v
      have z := row_sum D A 0 0
      simp only [pow_zero,mul_one] at z
      refine (congrFun (congrFun (congrFun z u) y) v).trans ?_
      simp only [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun h _ => ?_
      by_cases nz : A i j e h = 0
      · simp [nz]
      have := cap.1 e h i j nz
      unfold caps at this
      rw [weight_zero D (by omega),mul_zero,zero_smul];rfl
    simp [e,bracket,Harborth.EvenScalar.Grid.H]
  | succ k ih =>
    have z := box D r c A cap cond G hs hu ind p q k l hp hq (by omega) (by omega)
    rwa [bracket_q D r c A G hs hu cap _ _ _ _ hp,ih (l+1) (by omega) (by omega),add_zero] at z
end Vertical

theorem vertical_tests (D : Harborth.PoleCoefficients.Odd a d)
    (hx : D.x = EvenStage.rows _ _) (hu : D.u = EvenStage.cols _ _)
    (ha : 3 ≤ a) (hd : 3 ≤ d) (_la : L < a) (_ld : L < d)
    (r : Fin (2*a+1)) (t : Fin (2*d))
    (A : Array4 (Joint (2*a+1) (2*d)) m n) (_alt : Alt4 A)
    (cap : EndCols a d L A) (cond : Conditions D r t L (value A)) :
    ∀ p q k l : ℕ, p+2 ≤ d → q < d → k ≤ a → k+l ≤ 2*a →
    (D.along (root r t)).quad (D.along (root r t)).lift
      (fun u s v y => (u+v)*value A u s v y*u^p*v^q*s^k*y^l) = 0 := by
  let := charP_genField_zmod2 (2*a+1+2*d)
  let G : Grid (Joint (2*a+1) (2*d)) (2*d) (2*a+1) :=
    ⟨D.u,D.x,D.hu,D.hx,by omega,by omega⟩
  have ind : Independent G := by
    intro v w
    obtain ⟨δ,e⟩ := generic_velocity (n:=2*a+1+2*d) (Fin.addCases w v)
    refine ⟨δ,fun j => ?_,fun j => ?_⟩
    · simp [G,hu,EvenStage.cols,e]
    · simp [G,hx,EvenStage.rows,e]
  exact Vertical.tests D r t A cap cond G rfl rfl ind

#print axioms vertical_tests
end
end Harborth.EvenStage.BundleAll
