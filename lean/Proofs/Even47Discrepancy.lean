import Even47WindowSum
import Even47KeysBalance
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

variable {U : ℕ → Slot a d} {j : ℕ}

def errorAt (D : B1 a d) (U : ℕ → Slot a d) (j : ℕ) (z : Powers) :=
  if z.v < z.u then
    Compare.Z D s u (slices U) (z.s+z.y+1) (j-1) z.u z.v +
    testPair D (U (j-1)) z.u z.v (balanced a z).s (balanced a z).y
  else 0

def linearTest (a d : ℕ) (f : Powers → K a d) : Slot a d →ₗ[K a d] K a d :=
  ∑ z ∈ terms a d 0, f z • decode a d z

theorem linear_mono (f : Powers → K a d) {z : Powers} (hz : totalBox a d 0 z) :
    linearTest a d f (mono z) = f z := by
  classical
  simp only [linearTest,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [sum_eq_single_of_mem z (mem_terms.mpr hz)]
  · simp [decode_total _ _ hz]
  · intro e _ ne; simp [decode_total _ _ hz,ne]

theorem error_low (g : Ready D ha i J) (tw : Tower J U) (pr : Prior D J U j)
    (hj : 0 < j) {z : Powers} (hz : totalBox a d 0 z) (lo : z.u ≤ d) :
    errorAt D U j z = 0 := by
  unfold errorAt
  split
  · unfold totalBox at hz
    have b := balance_lt (a:=a) (e:=z.s) (h:=z.y+1) (by omega)
    have e := low_compare g tw pr lo (q:=z.v) (by omega) b.1 b.2 (m:=j-1) (by omega)
    rw [balance_sum,← Nat.add_assoc] at e
    rw [e]
    exact CharTwo.add_self_eq_zero _
  · rfl

open Harborth.EvenStage.General

def shifted (z : Powers) (j b : ℕ) : Powers := ⟨z.u-j-b,z.s,z.v+b,z.y⟩

theorem shift_box {z : Powers} (hz : totalBox a d 0 z) {b : ℕ} (hb : j+b ≤ z.u) :
    totalBox a d 0 (shifted z j b) := by
  simp only [shifted,totalBox] at *;omega

theorem part_eval (f : Powers → K a d) {z : Powers} (hz : totalBox a d 0 z) (j : ℕ) :
    linearTest a d f (columnPart z j) =
    ∑ b ∈ range (z.u+1-j), series (K a d) j b * f (shifted z j b) := by
  by_cases h : j ≤ z.u
  · have eq : columnPart (a:=a) (d:=d) z j =
        ∑ b ∈ range (z.u-j+1), series (K a d) j b • mono (shifted z j b) := by
      funext k p q r
      simp only [columnPart,atomPart,h,if_true,polyPart,sum_mul,Finset.sum_apply,Pi.smul_apply,
        smul_eq_mul,mono,pow_add,shifted]
      apply sum_congr rfl; intro b _
      ring
    rw [eq,map_sum,show z.u+1-j=z.u-j+1 by omega]
    apply sum_congr rfl; intro b hb
    rw [mem_range] at hb
    rw [map_smul,smul_eq_mul,linear_mono f (shift_box hz (by omega))]
  · have eq : columnPart (a:=a) (d:=d) z j = 0 := by
      funext k p q r; simp [columnPart,atomPart,h]
    simp [eq,show z.u+1-j=0 by omega]

#print axioms error_low
#print axioms part_eval
end
end Harborth.Even47.Ordered
