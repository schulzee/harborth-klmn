import Even47KeysCancelBands
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Limits
noncomputable section
variable {a d c t i j α β : ℕ} {D : B1 a d} {ha : 0 < a} {X : Slot a d}
set_option maxHeartbeats 1300000

theorem cancel_grids (aa : 2 ≤ a) (dd : 2 ≤ d) (f : col D c) (g : row D t)
    (i j : ℕ) :
    H D (wz a d * Yslot a d * leftTail a d j (d-1+c) * matchTail a d i (a-1+t) *
      cGrid ha f * rGrid ha g) = 0 := by
  simp only [leftTail,matchTail,mul_sum,sum_mul,map_sum,mul_smul_comm,smul_mul_assoc,
    map_smul,smul_eq_mul]
  apply sum_eq_zero; intro x hx
  apply sum_eq_zero; intro y hy
  simp only [mem_range] at hx hy
  have eq := col_row_powers (by omega : x+1 ≤ c+t) (by omega : y ≤ c+t) aa dd f g
    (fun k r => u k ^ (d-1+c-2*j-y) * s r ^ (a-1+t-(2*i+1)-x))
  have z : H D (wz a d * Yslot a d * mono ⟨d-1+c-2*j-y,0,y,0⟩ *
      mono ⟨0,a-1+t-(2*i+1)-x,0,x⟩ * cGrid ha f * rGrid ha g) = 0 := by
    refine Eq.trans (congrArg (viaSum D) ?_) eq
    funext k r b l
    simp only [Pi.mul_apply,wz,Yslot,mono,cGrid,rGrid,col_grid ha,row_grid ha,pow_succ,pow_zero]
    ring
  rw [z,mul_zero,mul_zero]

theorem cancel_mixed (aa : 2 ≤ a) (dd : 2 ≤ d) (hx : X ∈ W D ha)
    (hc : c ∈ Icc 1 (level a d)) (ht : t ∈ Icc 1 (level a d)) (i j : ℕ) :
    H D (wz a d * Yslot a d * leftTail a d j (d-1+c) * matchTail a d i (a-1+t) *
      bandSlot a d (d-1+c) X * rowBandSlot a d (a-1+t) X) = 0 := by
  have hF := cGrid_mem hx (mem_Icc.mp hc).1
  have hG := rGrid_mem hx (mem_Icc.mp ht).1
  generalize bandSlot a d (d-1+c) X = F₀ at hF ⊢
  generalize rowBandSlot a d (a-1+t) X = G₀ at hG ⊢
  induction hF using Submodule.span_induction with
  | mem _ hf =>
    obtain ⟨f,rfl⟩ := hf
    induction hG using Submodule.span_induction with
    | mem _ hg =>
      obtain ⟨g,rfl⟩ := hg
      exact cancel_grids aa dd f g i j
    | zero => simp
    | add x y _ _ h1 h2 => rw [mul_add,map_add,h1,h2,zero_add]
    | smul k x _ h => rw [mul_smul_comm,map_smul,h,smul_zero]
  | zero => simp
  | add x y _ _ h1 h2 => rw [mul_add,add_mul,map_add,h1,h2,zero_add]
  | smul k x _ h => rw [mul_smul_comm,smul_mul_assoc,map_smul,h,smul_zero]

#print axioms cancel_mixed
end
end Harborth.Even47.Ordered
