import Even47KeysShift
import Even47TermError
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

variable {U : ℕ → Slot a d} {j : ℕ}

theorem vertical_total (g : Ready D ha i J) (tw : Tower J U) (pr : Prior D J U j)
    (hj : 0 < j) :
    linearTest a d (errorAt D U j) (U j) = linearTest a d (tailV D J j) J := by
  let f := fun z => decode a d z J
  have cap (z) (hz : z ∈ terms a d i) : colCap d z := (mem_terms.mp hz).1
  have eq := tw.unique (parts_tower (terms a d i) f cap (restore g.shape.box).symm)
  conv_lhs => arg 2; rw [eq]
  conv_rhs => arg 2; rw [← restore g.shape.box]
  simp only [parts,map_sum,map_smul,smul_eq_mul]
  apply sum_congr rfl; intro z hz
  have t := mem_terms.mp hz
  rw [linear_mono _ (by unfold totalBox at t ⊢;omega : totalBox a d 0 z)]
  unfold f
  by_cases h : decode a d z J = 0
  · simp [h]
  rw [error_term g tw pr hj h]

def balancedSum (D : B1 a d) (V : Slot a d) (S : Finset Powers) (f : Powers → K a d) :=
  ∑ z ∈ S with z.v < z.u, f z * testPair D V z.u z.v (balanced a z).s (balanced a z).y

theorem square_vertical (dd : 0 < d) (g : Ready D ha i J) (tw : Tower J U)
    (pr : Prior D J U (j+1)) (S : Finset Powers) (f : Powers → K a d)
    (hs : ∀ z ∈ S, totalBox a d 0 z) (rep : U (j+1) = ∑ z ∈ S, f z • mono z) :
    Compare.square D s u (slices U) (j+1) + balancedSum D (U j) S f =
    linearTest a d (tailV D J (j+1)) J := by
  rw [← vertical_total g tw pr (by omega),expansion_of_prior dd tw g.alt pr S f
    (fun z hz => (hs z hz).1) rep]
  conv_rhs => arg 2; rw [rep]
  simp only [balancedSum,← sum_add_distrib,map_sum,map_smul,smul_eq_mul,sum_filter]
  apply sum_congr rfl; intro z hz
  rw [linear_mono _ (hs z hz)]
  by_cases h : z.v < z.u <;> simp [errorAt,h,mul_add]

#print axioms vertical_total
#print axioms square_vertical
end
end Harborth.Even47.Ordered
