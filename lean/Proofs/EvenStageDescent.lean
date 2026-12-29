import EvenStageDetector
import Descent

/-! Card 202, Lemma 5(b),(d),(e), final stage. The input is the
horizontal expansion (7) at j=L and a polynomial quotient of each
row by z^(L+1). No determinant or row vanishing hypothesis is needed. -/
namespace Harborth.EvenStage
open Harborth.Paper1 Harborth.Paper2 Harborth.Two Polynomial
noncomputable section
variable {K : Type} [Field K] {a d L r s m n : ℕ}

theorem Z_step (T : Fin m → Tournament (Fin n)) (x : Fin m → K) (w : Fin n → K)
    (Q : Fin m → K → K → K) (p q t : ℕ) :
    Z T x w Q (p+1) q t =
    Z T x w Q p (q+1) t + Z T x w (fun b u v => (u-v)*Q b u v) p q t := by
  unfold Z response
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← add_mul,← mul_add,← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [pow_succ,pow_succ]; ring

/-- At j=L the coefficient of x^(p-d+c-j) vanishes if p<d.
H records the horizontal functional on each D_c times one H_j coefficient. -/
def horizontal (d L : ℕ) (H : Fin (L+1) → ℕ → ℕ → ℕ → ℕ → K) (p q k l : ℕ) :=
  ∑ c, if d+L ≤ p+c.val then H c (p+c.val-(d+L)) q k l else 0

lemma horizontal_zero (H : Fin (L+1) → ℕ → ℕ → ℕ → ℕ → K) (p q k l : ℕ) (hp : p < d) :
    horizontal d L H p q k l = 0 :=
  Finset.sum_eq_zero fun c _ => if_neg (by omega)

/-- The two concrete inputs at the last square of a stage. -/
def LastStage (L : ℕ) (T : Fin (2*a) → Tournament (Fin (2*d))) (x : Fin (2*a) → K)
    (w : Fin (2*d) → K) (J : Table K r s) : Prop :=
  (∀ i j, ((J i j).eval X).natDegree < 2*a) ∧
  ∃ (Q : Fin (2*a) → BivPoly K (d-1) (d-2)) (H : Fin (L+1) → ℕ → ℕ → ℕ → ℕ → K),
    (∀ b u v, evalBiv (row J (x b)) u v = (u-v)^(L+1) * evalBiv (Q b) u v) ∧
    (∀ p < d, ∀ q < d, ∀ k < a, ∀ l ≤ a,
      Z T x w (fun b => evalBiv (Q b)) p q (k+l) =
        horizontal d L H p q k l + horizontal d L H q p k l)

theorem last_division [Infinite K] (hd : 2 ≤ d) (φ : GenField (2*d) (ZMod 2) →+* K)
    (T : Fin (2*a) → Tournament (Fin (2*d))) (x : Fin (2*a) → K)
    (hx : Function.Injective x) (J : Table K r s)
    (h : LastStage L T x (φ ∘ genNodes (2*d) (ZMod 2)) J) :
    ∃ P : Table K r s, ∀ i j, J i j = (X - C X)*P i j := by
  obtain ⟨degree,Q,H,hq,hz⟩ := h
  have z : Q = 0 := by
    apply last_detector hd φ T x hx
    intro p hp q hq k hk l hl
    rw [hz p hp q hq k hk l hl,horizontal_zero _ _ _ _ _ hp,horizontal_zero _ _ _ _ _ hq,add_zero]
  have empty (b) : row J (x b) = 0 := by
    let y (i : Fin (r+s+3)) := Infinite.natEmbedding K i.val
    have hy : Function.Injective y := (Infinite.natEmbedding K).injective.comp Fin.val_injective
    apply transitive_detector_nondegenerate rfl hy
    intro g
    simp only [transitiveForm,hq,z]; simp [evalBiv]
  have factor (i j) : X - C (X : K[X]) ∣ J i j := by
    apply dvd_iff_isRoot.mpr
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
    · exact fun b => congrFun (congrFun (empty b) i) j
    · simpa using degree i j
  choose P eq using factor
  exact ⟨P,eq⟩

theorem stage_descent [Infinite K] (hd : 2 ≤ d) (φ : GenField (2*d) (ZMod 2) →+* K)
    (T : Fin (2*a) → Tournament (Fin (2*d))) (x : Fin (2*a) → K)
    (hx : Function.Injective x) (J : Table K r s)
    (stages : ∀ i : ℕ, ∀ P : Table K r s, (∀ f g, J f g = (X - C X)^i * P f g) →
      P ≠ 0 → LastStage L T x (φ ∘ genNodes (2*d) (ZMod 2)) P) :
    J = 0 := by
  classical
  by_contra ne
  obtain ⟨f,hf⟩ := Function.ne_iff.mp ne
  obtain ⟨g,hg⟩ := Function.ne_iff.mp hf
  change J f g ≠ 0 at hg
  have all (i : ℕ) : ∃ P : Table K r s, ∀ u v, J u v = (X - C X)^i * P u v := by
    induction i with
    | zero => exact ⟨J,by simp⟩
    | succ i ih =>
      obtain ⟨P,hP⟩ := ih
      have nz : P ≠ 0 := by
        intro eq
        exact hg (by rw [hP,eq]; simp)
      obtain ⟨R,hR⟩ := last_division hd φ T x hx P (stages i P hP nz)
      exact ⟨R,fun u v => by rw [hP,hR,pow_succ,mul_assoc]⟩
  obtain ⟨P,hP⟩ := all ((J f g).natDegree + 1)
  have hdeg := natDegree_le_of_dvd (show (X - C X)^((J f g).natDegree + 1) ∣ J f g from
    ⟨P f g,hP f g⟩) hg
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at hdeg
  omega

#print axioms Z_step
#print axioms stage_descent
end
end Harborth.EvenStage

