import Even47SwapH
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

variable {p q α β c j r : ℕ} {U : ℕ → Slot a d}

theorem local_error (g : Ready D ha i J) (tw : Tower J U)
    (w : Compare.Window a d c i j α β r)
    (above : d < p+1) (hp : p+1+j+1 ≤ d+c) (hs : p+1+q+j+1 ≤ d+c+r) :
    (Compare.Z D s u (slices U) (α+β) 0 (p+1) q +
     Compare.Z D s u (slices U) (α+β) 0 p (q+1)) +
    (testPair D (U 0) (p+1) q α β + testPair D (U 0) p (q+1) α β) =
    VM D p α q β J := by
  have t := w.bounds above hp hs
  have e := w.aCap
  have f := w.bCap
  have test := g.horizontal (by omega)
  have z : VM D q β p α J = 0 :=
    vm_stage g.shape.box g.original (by omega) (by omega) (by omega) (by omega)
  rw [zero_rec g.shape g.vanish g.sym tw (by omega) (by omega) (by omega) (by omega),
    tw.start]
  unfold stepTest testPair
  rw [psi_split,psi_split,z,add_zero,
    h_swap (p:=q+1) (q:=p) (α:=β) (β:=α) test (by omega) (by omega) (by omega) (by omega),
    h_swap (p:=q) (q:=p+1) (α:=β) (β:=α) test (by omega) (by omega) (by omega) (by omega)]
  generalize hmon _ _ (p+1) _ q _ = x
  generalize hmon _ _ p _ (q+1) _ = y
  generalize hmon _ _ (q+1) _ p _ = z'
  generalize hmon _ _ q _ (p+1) _ = t'
  generalize VM D p α q β J = v
  change x+y+v+(z'+t')+(x+t'+(y+z')) = v
  rw [show x+y+v+(z'+t')+(x+t'+(y+z')) = v+(x+y+z'+t')+(x+y+z'+t') by abel,
    add_assoc,CharTwo.add_self_eq_zero,add_zero]

#print axioms local_error
end
end Harborth.Even47.Ordered
