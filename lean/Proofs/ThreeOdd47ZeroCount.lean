import ThreeOdd47ZeroMap
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Module
open Harborth.Even47 (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)
open LinearMap
variable (H : ZeroTests G)

theorem kernel_orthogonal (f : ker (Qmap G H)) (Q : smallA a b) :
    pairA G Q (kernelMap G H f) = 0 := by
  change cutA G (xi * wide0 f.val.val * Q.val) = 0
  have z : lead0 f.val.val = eta * 0 :=
    (qeq G H f.val).trans (congrArg (eta * ·) (mem_ker.mp f.property))
  simpa using mix_right G H f.val.property (Submodule.zero_mem (smallB a b)) z Q.property

theorem compare_dims {k U V W : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k U] [FiniteDimensional k V]
    (L : U →ₗ[k] Dual k V) (T : W →ₗ[k] V) (h : Function.Injective T)
    (orth : ∀ f Q, L Q (T f) = 0) :
    finrank k W + finrank k U ≤ finrank k V + finrank k (ker L) := by
  have sub : range T ≤ (range L).dualCoannihilator := by
    rintro _ ⟨f,rfl⟩
    apply (Submodule.mem_dualCoannihilator _).mpr
    rintro _ ⟨Q,rfl⟩
    exact orth f Q
  have u := Submodule.finrank_mono sub
  rw [finrank_range_of_inj h] at u
  have v := Subspace.finrank_add_finrank_dualCoannihilator_eq (range L)
  have s := L.finrank_range_add_finrank_ker
  omega

set_option maxHeartbeats 1200000 in
theorem zero_count :
    b0 G 0 ≤ (finrank (K a b) (ker (pairA G)) : ℤ) + finrank (K a b) (range (Qmap G H)) := by
  have u := compare_dims (k:=K a b) (U:=smallA a b) (V:=broad a b) (W:=ker (Qmap G H))
    (pairA G) (kernelMap G H) (kernel_inj G H) (kernel_orthogonal G H)
  have m := (Qmap G H).finrank_range_add_finrank_ker
  have sm : finrank (K a b) (smallA a b) = a*(b*a) := (layer_dim a b b).2
  have br : finrank (K a b) (broad a b) = a*((b+1)*a) := by
    rw [broad_eq]; exact (layer_dim a b _).2
  have q := dimB G 0
  rw [sm] at u
  rw [br,show a*((b+1)*a) = a*(b*a)+a^2 by ring] at u
  unfold b0
  rw [← Nat.cast_pow]
  omega

#print axioms zero_count
end
end Harborth.ThreeOdd47.Slot.Lim
