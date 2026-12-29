import Even47KeysSquare
namespace Harborth.Even47.Ordered
open Finset Harborth.EvenScalar Harborth.Paper2
noncomputable section
variable {a d p q e l : ℕ}
set_option maxHeartbeats 1000000

def paired {k : Type} [Field k] (x : A a → k) (i j : A a) (p q : ℕ) :=
  weight x i * weight x j * x i ^ p * x j ^ q

theorem col_velocity (a d n : ℕ) :
    ∃ δ : Velocity (K a d), (∀ i, δ (u i) = weight u i * u i ^ n) ∧
      (∀ r, δ (s r) = 0) ∧ (∀ r, δ (weight s r) = 0) := by
  let emb : A d ↪ T a d ⊕ T a d := ⟨fun i => .inl (.inr i), by intro i j h; simpa using h⟩
  obtain ⟨δ,hδ,hx⟩ := list_velocity emb n
  have hs (r : A a) : δ (s r) = 0 :=
    hx (.inl (.inl r)) (by rintro ⟨i,h⟩; exact Sum.inr_ne_inl (Sum.inl.inj h))
  refine ⟨δ,hδ,hs,fun r => ?_⟩
  rw [weight_eq,lagWt_eq_lagrangeWeight]
  exact d_const s_injective δ hs r

theorem diff_const {k : Type} [Field k] [CharP k 2] (δ η : Velocity k) (a b x : k)
    (hd : δ a = 0) (he : η a = 0) :
    η (δ (a*b*x^2)) = a*η (δ b)*x^2 := by
  simp only [velocity_mul,d_sq,hd,he,mul_zero,zero_add,add_zero]
  ring

def diffTerm (r t : A a) (i j : A d) (x : K a d) :=
  weight s r * weight s t * s r * (weight u i * weight u j * u i) * x^2

theorem differentiate (hp : p ≤ d) (hq : q < d) (he : e ≤ a) (hl : l < a) :
    ∃ δ : K a d →+ K a d, ∀ r t i j x,
      δ (diffTerm r t i j x) = (paired s r t e l * paired u i j p q * x)^2 := by
  obtain ⟨X,hX,xs,xw⟩ := col_velocity a d (2*p)
  obtain ⟨Y,hY,ys,yw⟩ := col_velocity a d (2*q+1)
  let emb : A a ↪ T a d ⊕ T a d := ⟨fun r => .inl (.inl r),by intro r t h; simpa using h⟩
  obtain ⟨A,hA,_⟩ := list_velocity emb (2*e)
  obtain ⟨B,hB,_⟩ := list_velocity emb (2*l+1)
  refine ⟨⟨⟨fun z => B (A (Y (X z))),by simp⟩,by intros; simp⟩,?_⟩
  intro r t i j x
  change B (A (Y (X (diffTerm r t i j x)))) = _
  unfold diffTerm paired
  rw [diff_const X Y _ _ _ (by simp [xs,xw]) (by simp [ys,yw]),
    pair_deriv u_injective hp hq X Y hX hY, mul_assoc, ← mul_pow]
  rw [velocity_mul A,d_sq,mul_zero,zero_add,velocity_mul B,d_sq,mul_zero,add_zero,
    pair_deriv s_injective he hl A B hA hB]
  ring

theorem binary_square (z : F) : (algebraMap F (K a d) z)^2 = algebraMap F (K a d) z := by
  rw [← map_pow,show z^2=z by revert z; decide]

theorem square_inj {x y : K a d} (h : x^2 = y^2) : x = y := by
  apply CharTwo.add_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [CharTwo.add_sq,h,CharTwo.add_self_eq_zero]

def Acts (δ : K a d →+ K a d) (p q e l : ℕ) :=
  ∀ r t i j x, δ (diffTerm r t i j x) = (paired s r t e l * paired u i j p q * x)^2

theorem diff_square {δ : K a d →+ K a d} (act : Acts δ p q e l)
    (D : B1 a d) (B : Sequence a d) (m : ℕ) :
    δ (Compare.square D s u B m) = (Compare.Z D s u B (e+l) m p q)^2 := by
  simp only [Compare.square,Compare.Z,Compare.row,mul_sum,map_sum,CharTwo.sum_sq]
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  let z := Path.entry (k:=K a d) D r i r j
  have hz : z^2 = z := binary_square _
  refine Eq.trans (congrArg δ ?_) ((act r r i j (z*B m r i j)).trans ?_)
  · unfold diffTerm; rw [mul_pow,hz]; unfold z; ring
  · unfold paired z; rw [pow_add]; ring

theorem diff_mask {δ : K a d →+ K a d} (act : Acts δ p q e l)
    (r t : A a) (i j : A d) (x z : K a d) (hz : z^2 = z) :
    δ (weight s r * weight u i * weight s t * weight u j * z *
      (s r * (u i + u j) * x * x)) =
    (weight s r * weight u i * weight s t * weight u j * z *
      (x * (u i ^ p * s r ^ e * u j ^ q * s t ^ l +
            u i ^ q * s r ^ e * u j ^ p * s t ^ l)))^2 := by
  have h := congrArg₂ (· + ·) (act r t i j (z*x)) (act r t j i (z*x))
  rw [← map_add,← CharTwo.add_sq] at h
  refine Eq.trans (congrArg δ ?_) (h.trans (congrArg (· ^ 2) ?_))
  · unfold diffTerm; rw [mul_pow,hz]; ring
  · unfold paired; ring

theorem diff_H {δ : K a d →+ K a d} (act : Acts δ p q e l) (D : B1 a d)
    (J : Slot a d) : δ (H D (sz a d * J * J)) =
      (H D (J * (mono ⟨p,e,q,l⟩ + mono ⟨q,e,p,l⟩)))^2 := by
  change δ (viaSum D _) = (viaSum D _)^2
  simp only [viaSum,map_sum,CharTwo.sum_sq,sz,mono,
    Pi.mul_apply,Pi.add_apply]
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro t _
  apply sum_congr rfl; intro j _
  apply diff_mask act
  simp only [Path.via,CharTwo.add_sq,binary_square]

#print axioms differentiate
#print axioms diff_square
#print axioms diff_H
end
end Harborth.Even47.Ordered
