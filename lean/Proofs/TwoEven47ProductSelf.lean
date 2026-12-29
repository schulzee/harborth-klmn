import TwoEven47ProductBase
namespace Harborth.TwoEven47.Positive
open Even47 Even47.Ordered Even47.Path Finset Special Grid
noncomputable section
variable {a d j k i : ℕ} {D : B1 a d} {z w : ℕ → Slot a d}
set_option maxHeartbeats 1200000

theorem like_product {e : ℕ → Slot a d} {P : ℕ → Powers → Prop}
    {C : Powers → Prop} (hs : ∀ i, 0 < i → e i = z i)
    (hc : e 0 + z 0 ∈ spanOf C)
    (hz : ∀ i, i ≤ j → z i ∈ spanOf (P i))
    (hd : ∀ f, C f → f.y < a ∧ f.v < d)
    (hp : ∀ i, i ≤ j → ∀ f, P i f → f.y < a ∧ f.v < d)
    {f : Powers} (hf : f.y+2 ≤ a ∧ f.v+2 ≤ d ∧ f.y+i < a ∧ f.v+i < d)
    (test : i ≤ j → M D (wz a d * tail j i e * mono (raise i f)) = 0) :
    M D (wz a d * tail j 0 z * mono f) = 0 := by
  rw [prod_correction hs,mul_add,add_mul,map_add]
  have cf : M D (wz a d * (e 0 + z 0) * mono f) = 0 := by
    refine short_product hc (mon_mem f (P := fun g => g = f) rfl) ?_
    rintro g hg _ rfl
    have := hd g hg
    omega
  rw [cf,add_zero]
  let n := min i (j+1)
  rw [tail_split_prod j n e (min_le_right ..),mul_add,add_mul,map_add]
  have lo : M D (wz a d * (∑ h ∈ range n, V a d ^ h * e h) * mono f) = 0 := by
    rw [mul_sum,sum_mul,map_sum]
    apply sum_eq_zero
    intro h hh
    have lt := mem_range.mp hh
    unfold n at lt
    have box : e h ∈ spanOf (fun g => g.y < a ∧ g.v < d) := by
      by_cases h0 : h = 0
      · subst h
        have hh' := Submodule.add_mem _ (lift_span hd hc) (lift_span (hp 0 (by omega)) (hz 0 (by omega)))
        have eq : z 0 + z 0 = 0 := by funext q p t r; exact CharTwo.add_self_eq_zero _
        rwa [add_assoc,eq,add_zero] at hh'
      rw [hs _ (by omega)]
      exact lift_span (hp h (by omega)) (hz h (by omega))
    generalize e h = E at box ⊢
    induction box using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨r,hr,rfl⟩ := hg
      rw [V_power]
      refine short_product (mon_mem _ (P := fun g => g = raise h r) rfl)
        (mon_mem _ (P := fun g => g = f) rfl) ?_
      rintro _ rfl _ rfl
      simp only [raise];omega
    | zero => simp
    | add _ _ _ _ x y => rw [mul_add,mul_add,add_mul,map_add,x,y,add_zero]
    | smul c _ _ x => rw [mul_smul_comm,mul_smul_comm,smul_mul_assoc,map_smul,x,smul_zero]
  rw [lo,zero_add]
  by_cases le : i ≤ j
  · rw [show n = i by unfold n;omega]
    have t := test le
    rw [← V_power] at t
    convert t using 2 <;> ring
  · rw [show n = j+1 by unfold n;omega]
    simp [tail]

end
end Harborth.TwoEven47.Positive
