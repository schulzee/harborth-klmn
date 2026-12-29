import KTwoDefs
namespace Harborth.Two
open Harborth.Paper1 Polynomial
variable {K : Type} [Field K] {m n c : ℕ} {L : Labels K m n} {D : Crossings m n c}
variable {p q : T K n}

theorem value_factor (h : ∀ i j, p i j = (X - C X) * q i j) (x u y v : K) :
    value p x u y v = (y-x) * value q x u y v := by
  simp only [value, evalBiv, atXY, h, eval_mul, eval_sub, eval_X, eval_C, Finset.mul_sum, mul_assoc]

theorem value_right (q : T K n) (x u v : K) :
    ∃ f : K[X], ∀ y, f.eval y = value q x u y v := by
  refine ⟨∑ i, ∑ j, (q i j).map (evalRingHom x) * C (u ^ (i : ℕ)) * C (v ^ (j : ℕ)), ?_⟩
  intro y
  simp only [eval_finsetSum, eval_mul, eval_C, value, evalBiv, atXY]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have e := eval₂_at_apply (p := q i j) (evalRingHom x) (C y)
  change eval₂ (evalRingHom x) (eval x (C y)) (q i j) = eval x _ at e
  rw [eval_C] at e
  rw [eval_map, e]

theorem value_left (q : T K n) (u y v : K) :
    ∃ f : K[X], ∀ x, f.eval x = value q x u y v := by
  refine ⟨∑ i, ∑ j, (q i j).eval (C y) * C (u ^ (i : ℕ)) * C (v ^ (j : ℕ)), ?_⟩
  intro x
  simp only [eval_finsetSum, eval_mul, eval_C, value, evalBiv, atXY]

theorem Slice.division [Infinite K] (hp : Slice L p)
    (h : ∀ i j, p i j = (X - C X) * q i j) : Slice L q := by
  intro x u y v a b
  rcases a with a | a
  · obtain ⟨f,hf⟩ := value_right q x u v
    have z : (X - C x) * f = 0 := by
      apply Polynomial.funext
      intro t
      rw [eval_mul, eval_sub, eval_X, eval_C, hf, ← value_factor h, hp _ _ _ _ (.inl a) b, eval_zero]
    rw [(mul_eq_zero.mp z).resolve_left (X_sub_C_ne_zero x)] at hf
    simpa using (hf y).symm
  · obtain ⟨f,hf⟩ := value_left q u y v
    have z : (C y - X) * f = 0 := by
      apply Polynomial.funext
      intro t
      rw [eval_mul, eval_sub, eval_X, eval_C, hf, ← value_factor h, hp _ _ _ _ (.inr a) b, eval_zero]
    have e : C y - X ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (X_sub_C_ne_zero y)))
    rw [(mul_eq_zero.mp z).resolve_left e] at hf
    simpa using (hf x).symm

theorem coord_divide (h : ∀ i j, p i j = (X - C X) * q i j)
    (hz : coords L D p = 0) : coords L D q = 0 := by
  have aux (e f : Cell m n) (ne : e.1 ≠ f.1) (z : sample L p e f = 0) :
      sample L q e f = 0 := by
    unfold sample at *
    rw [value_factor h] at z
    exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr (L.hx.ne ne.symm))
  apply Prod.ext
  · funext i
    exact aux _ _ (D.rows i) (congrFun (congrArg Prod.fst hz) i)
  · funext i
    exact aux _ _ (D.rows i).symm (congrFun (congrArg Prod.snd hz) i)

def nullspace (L : Labels K m n) (D : Crossings m n c) : Set (T K n) :=
  {p | Bounded m p ∧ Slice L p ∧ coords L D p = 0}

theorem stable [Infinite K] (hp : p ∈ nullspace L D)
    (h : ∀ i j, p i j = (X - C X) * q i j) : q ∈ nullspace L D := by
  refine ⟨fun i j => ?_, hp.2.1.division h, coord_divide h hp.2.2⟩
  apply Box.divide
  rw [← h]
  exact hp.1 i j
#print axioms stable
end Harborth.Two
