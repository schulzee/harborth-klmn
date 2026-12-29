import SpokeDeltaEvaluate
namespace Harborth.BasePaper.Spoke.NoPole
open Harborth.BasePaper.Pencil Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {a d l m n : ℕ}
set_option maxHeartbeats 1700000
open Harborth.ParallelSmallOdd Harborth.Paper1
variable (φ : K →+* Fr K) {z : Fr K} {U V : Tensor K a d}


variable {φ}
theorem Prim.vertical (b : Prim φ z U V) (x t Y u : K) (hu : u ≠ 0)
    (ht : φ t = (δ K * cst K u)⁻¹) (hx : δ K * φ x = cst K x)
    (hY : φ Y = cst K Y) (α : Fin a) :
    Red (z * (δ K ^ (2*a) * (φ x)^α.val) * cst K u ^ d *
      φ (ev _ x Y (sample U x t))) 0 := by
  have f (p : Fin (d+1)) (i : Fin (a+1)) :
      Red (δ K ^ (2*a) * (φ x)^α.val * (δ K * φ x)^p.val * (φ x)^i.val) 0 := by
    have small : α.val+i.val < 2*a := by omega
    have e : δ K ^ (2*a) = δ K ^ (2*a-(α.val+i.val)) * δ K ^ (α.val+i.val) := by
      rw [← pow_add,Nat.sub_add_cancel small.le]
    have z0 : Red (δ K ^ (2*a-(α.val+i.val))) 0 :=
      by simpa only [zero_pow (by omega : 2*a-(α.val+i.val) ≠ 0)] using
        (Red.var (K:=K)).pow (2*a-(α.val+i.val))
    have t0 := z0.mul ((Red.const x).pow (p.val + (α.val+i.val)))
    rw [zero_mul] at t0
    rw [← hx] at t0
    convert t0 using 1
    rw [e,mul_pow,pow_add,mul_pow,pow_add,pow_add,pow_add]
    ring
  simpa only [zero_mul,sum_const_zero] using
    b.evaluate x x t Y u hu ht hY (δ K ^ (2*a) * (φ x)^α.val) (fun _ _ => 0) f

#print axioms Prim.vertical
end
end Harborth.BasePaper.Spoke.NoPole
