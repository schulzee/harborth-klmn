import Even47LocalError
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

variable {α β c j r : ℕ} {U : ℕ → Slot a d}

theorem compare_window (g : Ready D ha i J) (tw : Tower J U) (pr : Prior D J U j)
    (w : Compare.Window a d c i j α β r) :
    Compare.Comparison d c j r (Compare.Z D s u (slices U) (α+β))
      (fun m p q => testPair D (U m) p q α β) (fun p q => VM D p α q β J) := by
  have e := w.aCap
  have f := w.bCap
  have k := w.gCap
  constructor
  · intro m q hm hq
    exact low_compare g tw pr le_rfl hq (by omega) (by omega) hm
  · intro m p q hm above hp hs
    have l := w.bounds above hp hs
    have t := Compare.Z_rec D s u (slices U)
      (quotients_of_prior (by omega) tw g.alt pr) (α+β) m (p-1) q (by omega)
    have z := test_rec (m:=m) (p:=p-1) (q:=q) (α:=α) (β:=β) D tw (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at t z
    exact ⟨t,z⟩
  · intro p q above hp hs
    have z := local_error (p:=p-1) (q:=q) g tw w (by omega) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)] at z

theorem window_sum (g : Ready D ha i J) (tw : Tower J U) (pr : Prior D J U j)
    (w : Compare.Window a d c i j α β r) :
    (∑ b ∈ range (c-j), ((j-1+b).choose b : K a d) *
      (Compare.Z D s u (slices U) (α+β) (j-1) (d+c-1-j-b) (r+b) +
       testPair D (U (j-1)) (d+c-1-j-b) (r+b) α β)) =
    ∑ b ∈ range (c-2*j), ((2*j-1+b).choose b : K a d) *
      VM D (d+c-1-2*j-b) α (r+b) β J :=
  Compare.vertical w (compare_window g tw pr w)

#print axioms window_sum
end
end Harborth.Even47.Ordered
