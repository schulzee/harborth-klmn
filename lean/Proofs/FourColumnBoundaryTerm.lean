import FourColumnBoundaryScale

namespace Harborth.BasePaper.Spoke.Four
open Harborth.BasePaper.Spoke.NoPole Harborth.BasePaper.Pencil Harborth.ParallelSmallOdd
open Harborth.Paper1 Harborth.FourColumn Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {a n : ℕ}

open Coupled
variable {h : ℕ} (G : Grid K (2*a+1) 4) (D : TripArc.Stars (2*a+1) 4 (2*h+1))
  (U : I a h → I a h → K)

def termTable (e b f : ℕ) (y : Pt (2*a+1)) (v : Port4 (2*a+1)) :=
  (den G.w v)⁻¹ * G.w v ^ (e+1) * (den G.s y.1)⁻¹ * (den G.t y.2)⁻¹ *
    G.t y.2 ^ b * G.s y.1 ^ f * D1 U (G.w v) (G.s y.1)

variable [CharP K 2] (ht : ∀ i, G.t i ≠ 0)
include ht

lemma high_slot (q : I a h) (hq : h+2 ≤ q.k) (b f : ℕ) (y : Pt (2*a+1)) :
    coupled G q b f 1 y.1 y.2 =
      (den G.s y.1)⁻¹ * (den G.t y.2)⁻¹ * G.t y.2 ^ b * G.s y.1 ^ f * G.s y.1 ^ (q.j-2) := by
  rw [coupled_mono G q b f 1 (by omega) ht]
  have eq := q.hk
  rw [show min q.j 2 - (q.k-h) = 0 by omega,show q.k-h-1-1 = 0 by omega]
  simp only [pow_zero,add_zero,pow_add]; ring

lemma terminal_eq (sup : Supported U) (e b f : ℕ) :
    termTable G U e b f =
      ∑ p, ∑ q, if p.k+1 = h then U p q •
        (fun y v => G.spoke (e+1) p.j v * coupled G q b f 1 y.1 y.2) else 0 := by
  funext y v
  simp only [termTable,D1,mul_sum,Finset.sum_apply]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  split
  · rename_i hk
    simp only [Pi.smul_apply,smul_eq_mul,Grid.spoke]
    by_cases z : U p q = 0
    · simp [z]
    have ht' := sup p q z
    rw [high_slot G ht q (by omega)]
    ring
  · simp

theorem fill_terminal (sup : Supported U) (ho : Terminal G D U 1) (i k) (e b f : ℕ)
    (he : e < a) (hb : b ≤ 2) (hf : f < a) :
    flow (ribbon D K) i k (termTable G U e b f) = 0 := by
  rw [← ho i k (e+1) b f (by omega) (by omega) (by omega),terminal_eq G U ht sup]
  simp only [map_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  split
  · rw [map_smul,flow_pair]
    rfl
  · exact map_zero _

#print axioms fill_terminal
end
end Harborth.BasePaper.Spoke.Four
