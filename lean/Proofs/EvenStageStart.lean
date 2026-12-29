import EvenStageZero
import EvenStageChain

/-! Card 202, Lemma 5(a,c). Link the bit pairing to the local
tournaments and establish the diagonal tests for every original member. -/
namespace Harborth.EvenStage.Data
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d L m n : ℕ}

def tournaments (D : Data K m n) (adj : Adjacency D.matrix) (b : Fin m) : Tournament (Fin n) where
  adj i j := if i = j then 0 else if D.bit b i b j then 1 else 0
  irrefl i := by simp
  complete i j ne := by
    have e := adj b i b j
    simp only [if_neg ne,if_neg (Ne.symm ne),matrix,if_true,add_zero,sub_eq_add_neg,CharTwo.neg_eq] at *
    cases h : D.bit b i b j <;> cases g : D.bit b j b i <;> simp [h,g,char2_add_self] at e ⊢

lemma common_lift (D : Data K m n) (adj : Adjacency D.matrix)
    (J : Coeff K a d L) (Q : Fin m → K → K → K)
    (eq : ∀ b x y, eval J x (D.x b) y (D.x b) = (x-y)*Q b x y) :
    D.common J = liftedRow (D.tournaments adj) D.u Q := by
  funext b i j
  unfold common liftedRow
  rw [eq]
  by_cases h : i = j
  · simp [h]
  simp only [tournaments,if_neg h,matrix,mul_assoc]
  split <;> simp

abbrev Original (a d : ℕ) := Data (Joint (2*a) (2*d)) (2*a) (2*d)
local instance jointChar (m n : ℕ) : CharP (Joint m n) 2 := charP_genField_zmod2 (m+n)

theorem initial_tests (D : Original a d)
    (hx : D.x = rows _ _) (hu : D.u = cols _ _)
    (r : Fin (2*a)) (t : Fin (2*d)) (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {J : Coeff (Joint (2*a) (2*d)) a d L}
    (hJ : J ∈ (D.along (root r t)).space a d L 0)
    (Q : Fin (2*a) → Joint (2*a) (2*d) → Joint (2*a) (2*d) → Joint (2*a) (2*d))
    (eq : ∀ b x y, eval J x (D.x b) y (D.x b) = (x-y)*Q b x y)
    (p q k l : ℕ) (hp : p ≤ d) (hq : q < d) (hk : k ≤ a) (hl : l ≤ a) (sum : k+l < 2*a) :
    Z (D.tournaments adj) D.x D.u Q p q (k+l) =
      rawF D.x D.u ((D.along (root r t)).edges J) p q k l +
      rawF D.x D.u ((D.along (root r t)).edges J) q p k l := by
  rw [← rawZ_eq,← D.common_lift adj J Q eq]
  exact D.stage_zero hx hu r t ho adj hJ p q k l hp hq hk hl sum

theorem initial_diagonal (D : Original a d)
    (hx : D.x = rows _ _) (hu : D.u = cols _ _)
    (r : Fin (2*a)) (t : Fin (2*d)) (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {J : Coeff (Joint (2*a) (2*d)) a d L}
    (hJ : J ∈ (D.along (root r t)).space a d L 0)
    (Q : Fin (2*a) → Joint (2*a) (2*d) → Joint (2*a) (2*d) → Joint (2*a) (2*d))
    (eq : ∀ b x y, eval J x (D.x b) y (D.x b) = (x-y)*Q b x y)
    (i : ℕ) (hi : i < d) (j : ℕ) (hj : j < 2*a) :
    Z (D.tournaments adj) D.x D.u Q i i j = 0 := by
  have h := D.initial_tests hx hu r t ho adj hJ Q eq i i (min a j) (j-a)
    hi.le hi (by omega) (by omega) (by omega)
  rw [show min a j + (j-a) = j by omega,char2_add_self] at h
  exact h

theorem initial_alternating (D : Original a d)
    (hx : D.x = rows _ _) (hu : D.u = cols _ _)
    (r : Fin (2*a)) (t : Fin (2*d)) (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {J : Coeff (Joint (2*a) (2*d)) a d L}
    (hJ : J ∈ (D.along (root r t)).space a d L 0)
    {f : Fin (2*a) → Tri (Joint (2*a) (2*d)) (2*d)}
    (hf : ∀ b, Tri.Sym (f b)) (hb : ∀ b, Tri.Bound (f b))
    (eq : ∀ b x y, eval J x (D.x b) y (D.x b) = (x-y)*Tri.value (f b) x y) :
    ∀ b v, Tri.value (f b) v v = 0 := by
  have ind : Tri.Independent D.u := by rw [hu]; exact Tri.cols_independent _ _
  have := t.isLt
  exact Tri.all_rows D.hx D.hu (by omega) ind (D.tournaments adj) hf hb
    (D.initial_diagonal hx hu r t ho adj hJ _ eq)

#print axioms initial_diagonal
#print axioms initial_alternating
end
end Harborth.EvenStage.Data

