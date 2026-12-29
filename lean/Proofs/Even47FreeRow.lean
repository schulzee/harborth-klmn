import Even47RowSmall
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

variable {m n : ℕ} {Q : Slot a d}
abbrev degS (a d n : ℕ) := spanOf (a:=a) (d:=d) (smallRow n)

theorem degS_mul (h : J ∈ degS a d m) (g : Q ∈ degS a d n) : J * Q ∈ degS a d (m+n) := by
  induction h using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨e,he,rfl⟩ := he
    induction g using Submodule.span_induction with
    | mem _ hf =>
      obtain ⟨f,hf,rfl⟩ := hf
      rw [show (mono e * mono f : Slot a d) = mono ⟨e.u+f.u,e.s+f.s,e.v+f.v,e.y+f.y⟩ by
        funext k r b t;simp only [Pi.mul_apply,mono,pow_add];ring]
      exact mon_mem _ (Nat.add_le_add he hf)
    | zero => rw [mul_zero];exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add];exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [mul_smul_comm];exact Submodule.smul_mem _ _ hx
  | zero => rw [zero_mul];exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul];exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc];exact Submodule.smul_mem _ _ hx

theorem degS_const (g : ∀ k p q b t, J k p b t = J k q b t)
    (h : Q ∈ degS a d n) (hn : n+2 ≤ 2*a) : VV D (J * Q) = 0 := by
  induction h using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨e,he,rfl⟩ := he
    unfold smallRow at he
    have z (k b : A d) (t : A a) :
        ∑ p, weight s p * (J * mono e : Slot a d) k p b t = 0 := by
      rw [← mul_zero (J k t b t * u k ^ e.u * u b ^ e.v * s t ^ e.y),
        ← free (s_injective (a:=a) (d:=d)) (m:=e.s) (by omega),mul_sum]
      apply sum_congr rfl; intro p _
      simp only [Pi.mul_apply,mono,g k p t b t];ring
    simp only [VV,LinearMap.coe_mk,AddHom.coe_mk,Limits.vertical,z,mul_zero,sum_const_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add,map_add,hx,hy,zero_add]
  | smul c x _ hx => rw [mul_smul_comm,map_smul,hx,smul_zero]

theorem free_band (D : B1 a d) (aa : 2 ≤ a) (h : Shape i J) (hn : d ≤ n)
    (g : Q ∈ degS a d a) (j : ℕ) :
    VV D (zSlot a d * Q * Yslot a d * leftTail a d j n * bandSlot a d n J) = 0 := by
  have e : bandSlot a d n J ∈ degS a d (a-2) := by
    refine Submodule.span_le.mpr ?_ (band_cap h hn)
    rintro _ ⟨e,he,rfl⟩
    apply mon_mem;unfold smallRow;omega
  rw [show zSlot a d * Q * Yslot a d * leftTail a d j n * bandSlot a d n J =
    (zSlot a d * Yslot a d * leftTail a d j n) * (Q * bandSlot a d n J) by ring]
  apply degS_const _ (degS_mul g e) (by omega)
  intros;simp [zSlot,Yslot,leftTail,Finset.sum_apply,mono]

#print axioms free_band
end
end Harborth.Even47.Ordered
