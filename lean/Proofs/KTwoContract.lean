import KTwoPair

/-! Contraction against endpoint potentials on the live cells. -/
namespace Harborth.Two
variable {K : Type} [Field K] {m n : ℕ}

def live (L : Labels K m n) (e : Cell m n) : Prop :=
  ¬ ((e.1 = L.a ∨ e.1 = L.b) ∧ (e.2 = L.s ∨ e.2 = L.t))

instance (L : Labels K m n) (e : Cell m n) : Decidable (live L e) := by
  unfold live
  infer_instance

variable [CharP K 2]

private theorem side (L : Labels K m n) (B : Cell m n → K)
    (row0 : ∀ i, ∑ j, B (i,j) = 0) (col0 : ∀ j, ∑ i, B (i,j) = 0)
    (clean : B (L.a,L.t) = 0 ∧ B (L.b,L.s) = 0)
    (u : Row m → K) (v : Row n → K) (ha : u L.a = v L.s) (hb : u L.b = v L.t) :
    (∑ e : Cell m n, if live L e then B e * (u e.1 + v e.2) else 0) = 0 := by
  have full : (∑ e : Cell m n, B e * (u e.1 + v e.2)) = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [mul_add, Finset.sum_add_distrib]
    apply add_eq_zero_iff_eq_neg.mpr
    rw [Finset.sum_comm (f := fun i j => B (i,j) * v j)]
    simp only [← Finset.sum_mul, row0, col0, zero_mul, Finset.sum_const_zero, neg_zero]
  refine Eq.trans (Finset.sum_congr rfl ?_) full
  rintro ⟨i,j⟩ _
  split
  · rfl
  · rename_i h
    have phantom := not_not.mp (show ¬ ¬ ((i = L.a ∨ i = L.b) ∧ (j = L.s ∨ j = L.t)) from h)
    rcases phantom with ⟨rfl|rfl, rfl|rfl⟩ <;>
      simp [ha, hb, clean.1, clean.2, CharTwo.add_self_eq_zero]

/-- Mask the two endpoint sums separately. A phantom in the opposite slot
    must suppress the entire corresponding potential, even on the diagonal. -/
theorem grid_contract (L : Labels K m n) (A R : Matrix2 K m n)
    (bal : Balanced L A) (clean : Clean L A)
    (U : Row m → Cell m n → K) (V : Row n → Cell m n → K)
    (W : Row m → Cell m n → K) (Z : Row n → Cell m n → K)
    (ha : U L.a = V L.s) (hb : U L.b = V L.t)
    (ha' : W L.a = Z L.s) (hb' : W L.b = Z L.t)
    (dead : ∀ e f, ¬ live L e ∨ ¬ live L f → R e f = 0)
    (active : ∀ e f, live L e → live L f →
      R e f = U e.1 f + V e.2 f + W f.1 e + Z f.2 e) :
    (∑ e : Cell m n, ∑ f : Cell m n, A e f * R e f) = 0 := by
  let X := fun e f => if live L f then
    (if live L e then A e f * (U e.1 f + V e.2 f) else 0) else 0
  let Y := fun e f => if live L e then
    (if live L f then A e f * (W f.1 e + Z f.2 e) else 0) else 0
  have splitR (e f) : A e f * R e f = X e f + Y e f := by
    by_cases he : live L e
    · by_cases hf : live L f
      · simp only [X, Y, if_pos he, if_pos hf, active e f he hf, add_assoc, mul_add]
      · simp [X, Y, hf, dead e f (.inr hf)]
    · simp [X, Y, he, dead e f (.inl he)]
  simp only [splitR, Finset.sum_add_distrib]
  have left : (∑ e, ∑ f, X e f) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro f _
    by_cases hf : live L f
    · simp only [X, if_pos hf]
      exact side L (fun e => A e f) (fun i => bal.1 i f) (fun j => bal.2.1 j f)
        (clean.first f) (fun i => U i f) (fun j => V j f) (congrFun ha f) (congrFun hb f)
    · simp [X, hf]
  rw [left, zero_add]
  apply Finset.sum_eq_zero
  intro e _
  by_cases he : live L e
  · simp only [Y, if_pos he]
    exact side L (A e) (fun i => bal.2.2.1 i e) (fun j => bal.2.2.2 j e)
      (clean.second e) (fun i => W i e) (fun j => Z j e) (congrFun ha' e) (congrFun hb' e)
  · simp [Y, he]

#print axioms grid_contract
end Harborth.Two
