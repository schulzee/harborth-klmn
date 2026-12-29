import ThreeOdd47Complement
import Even47ColumnDeriv
namespace Harborth.ThreeOdd47.Slot
open Finset Harborth.EvenScalar Harborth.Paper2
open Harborth.Even47 (velocity variableNode weight Velocity)
open Harborth.Even47.Ordered (velocity_mul weight_nonzero)
noncomputable section
variable {a b : ℕ}

theorem extract (f : Grid a b → K a b)
    (h : ∑ p : O a, ∑ q : O b, (weight x p * weight y q * f (p,q))^2 * x p * y q = 0) :
    ∀ p, f p = 0 := by
  rintro ⟨p,q⟩
  obtain ⟨D,hD⟩ := velocity (fun z : T a b ⊕ T a b => if .inl (.inl p) = z then 1 else 0)
  obtain ⟨E,hE⟩ := velocity (fun z : T a b ⊕ T a b => if .inl (.inr q) = z then 1 else 0)
  have dx (i : O a) : D (x i) = if p = i then 1 else 0 := by
    change D (variableNode (.inl (.inl i))) = _
    simp [hD]
  have dy (i : O b) : D (y i) = 0 := by
    change D (variableNode (.inl (.inr i))) = _
    simp [hD]
  have ey (i : O b) : E (y i) = if q = i then 1 else 0 := by
    change E (variableNode (.inl (.inr i))) = _
    simp [hE]
  have h₁ := congrArg D h
  simp only [map_sum,velocity_mul D,d_sq,dx,dy,mul_zero,add_zero,zero_add,mul_ite,mul_one,
    ite_mul,map_zero] at h₁
  have h₂ := congrArg E h₁
  simp only [map_sum,velocity_mul E,d_sq,ey,mul_zero,add_zero,zero_add,
    apply_ite E,mul_ite,mul_one,ite_mul,map_zero] at h₂
  simpa [weight_nonzero xin,weight_nonzero yin] using h₂

#print axioms extract
end
end Harborth.ThreeOdd47.Slot
