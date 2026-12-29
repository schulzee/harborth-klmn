import TwoEven47GridAPI
namespace Harborth.TwoEven47.Positive
open Even47 Even47.Ordered Even47.Path Finset Special
noncomputable section
variable {a d j k i : ℕ} {D : B1 a d} {z w : ℕ → Slot a d}
set_option maxHeartbeats 1200000

theorem short_product {P Q : Powers → Prop} {J L : Slot a d}
    (hJ : J ∈ spanOf P) (hL : L ∈ spanOf Q)
    (ok : ∀ e, P e → ∀ f, Q f → e.y+f.y+3 ≤ 2*a ∧ e.v+f.v+3 ≤ 2*d) :
    M D (wz a d * J * L) = 0 := by
  refine bilinear _ ?_ hJ hL
  intro e he f hf
  have h := ok e he f hf
  have t (u v : ℕ) (hu : u ≤ 1) (hv : v ≤ 1) :
      M D (mono (shiftP e f u v)) = 0 := by
    apply free; simp only [short,shiftP]; omega
  rw [four_terms,map_add,map_add,map_add,t 0 0 (by decide) (by decide),t 0 1 (by decide) (by decide),
    t 1 0 (by decide) (by decide),t 1 1 (by decide) (by decide)]
  simp

theorem tail_split_prod (j i : ℕ) (z : ℕ → Slot a d) (hi : i ≤ j+1) :
    tail j 0 z = (∑ h ∈ range i, V a d ^ h * z h) + V a d ^ i * tail j i z := by
  simp only [tail,Nat.sub_zero,zero_add]
  conv_lhs => rw [← Nat.add_sub_of_le hi, sum_range_add]
  simp only [mul_sum,pow_add,mul_assoc]

theorem prod_correction {e : ℕ → Slot a d} (same : ∀ i, 0 < i → e i = z i) :
    tail j 0 z = tail j 0 e + (e 0 + z 0) := by
  rw [tail_split_prod j 1 z (by omega),tail_split_prod j 1 e (by omega)]
  have h : tail j 1 e = tail j 1 z := by
    unfold tail
    exact sum_congr rfl fun i _ => by rw [same _ (by omega)]
  rw [h,sum_range_one,sum_range_one,pow_zero,one_mul,one_mul]
  have eq : e 0 + e 0 = 0 := by funext q p t r; exact CharTwo.add_self_eq_zero _
  linear_combination -eq

end
end Harborth.TwoEven47.Positive
