import Harborth.Count.Odd.Extension
import Harborth.Tables.Count
import Harborth.Count.Common.Slot

/-!
# The count for an odd grid and an odd third part: Cut
Paper: Section `sec:count`, Proposition `prop:redfirst`.
Parts: Cut, Variance, Transfer, Scalar. Last result: `dim_upB`.
-/

/-! ### Cut -/
section
namespace Harborth.OddGrid
open Finset Harborth.Chains Harborth.Chains.Pencil Harborth.Upper Harborth.Cycles
open Harborth.Common (F A BipTable)
noncomputable section
variable {a h n : ℕ}

abbrev k (a h : ℕ) := a+h+1
abbrev Merged (a h n : ℕ) := A (k a h) × Fin n
abbrev Edges (a h n : ℕ) := Edge (2*a+1) (2*h+1) n
def ix (a h : ℕ) : A (k a h) ≃ T a h :=
  (Fintype.equivFinOfCardEq (by simp [T,O,k]; omega)).symm

def edge (e : Merged a h n) : Edges a h n := starC e.2 (ix a h e.1)
def pad (u : Merged a h n → F) (e : Edges a h n) : F :=
  ∑ t, if edge t = e then u t else 0

theorem pad_sum (u : Merged a h n → F) (f : Edges a h n → F) :
    ∑ e, pad u e * f e = ∑ t, u t * f (edge t) := by
  simp only [pad,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

def place (p : A (k a h)) : Vertex (2*a+1) (2*h+1) n :=
  Sum.elim Sum.inl (fun i => .inr (.inl i)) (ix a h p)
def out (i : Fin n) : Vertex (2*a+1) (2*h+1) n := .inr (.inr i)

theorem at_ends (p : A (k a h)) (i : Fin n) (f : Vertex (2*a+1) (2*h+1) n → F) :
    f (PL.first (edge (p,i))) + f (PL.lastV (edge (p,i))) = f (place p) + f (out i) := by
  unfold edge place
  cases ix a h p <;> simp [PL.first,PL.lastV,ends,starC,out,add_comm]

theorem pad_cycle (u : Merged a h n → F) (hr : ∀ p, ∑ i, u (p,i) = 0)
    (hc : ∀ i, ∑ p, u (p,i) = 0) : cycle PL.first PL.lastV (pad u) := by
  have z (f : Vertex (2*a+1) (2*h+1) n → F) :
      ∑ e, pad u e * (f (PL.first e) + f (PL.lastV e)) = 0 := by
    rw [pad_sum,Fintype.sum_prod_type]
    simp only [at_ends,mul_add,sum_add_distrib]
    rw [sum_comm (f:=fun p i => u (p,i) * f (out i))]
    simp [← sum_mul,hr,hc]
  intro v
  simpa [mul_add,mul_ite,sum_add_distrib] using z (fun t => if t = v then 1 else 0)

theorem sep (p q : A (k a h)) (i j : Fin n) :
    Independent (edge (p,i)) (edge (q,j)) ↔ p ≠ q ∧ i ≠ j := by
  rw [← (ix a h).injective.ne_iff]
  unfold edge
  cases ix a h p <;> cases ix a h q <;> simp [Independent,starC,ends,and_comm]

def cut (B : B1 a h n) : BipTable (k a h) (Fin n) where
  R e f := B.bit (edge e) (edge f)
  incident i p q hne := by
    apply B.adj
    · have he := (ix a h).injective.ne hne
      unfold edge
      revert he
      cases ix a h p <;> cases ix a h q <;> simp [starC]
    · simp [sep]
  separate i j p q hi hp := B.disjoint _ _ ((sep ..).mpr ⟨hp,hi⟩)
  cycles u v ur uc vr vc := by
    have h := B.products _ _ (pad_cycle u ur uc) (pad_cycle v vr vc)
    have bits : ∀ z : F, ZMod.castHom (dvd_refl 2) F z = z := by
      intro z
      rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide) z with e|e <;> simp [e]
    simp_rw [bits,mul_assoc,← mul_sum,pad_sum] at h
    simpa only [mul_assoc,mul_sum] using h

end
end Harborth.OddGrid
end

/-! ### Variance -/
section
namespace Harborth.OddGrid
open Finset Harborth.Lists.Positive.Filtration Harborth.Formula
open Harborth.Common (F A BipTable)
noncomputable section

def beta (d e : ℕ) := (d-e)+(e-(d+1))
def marginal (d : ℕ) (m : ℕ → ℤ) (s : ℕ) :=
  ∑ e ∈ range (2*d+2), if s < beta d e then m e else 0
def variance (d : ℕ) (m : ℕ → ℤ) :=
  ∑ s ∈ range d, ((s:ℤ)+1) * marginal d m s

theorem triangle (b : ℕ) : 2 * (∑ i ∈ range b, ((i:ℤ)+1)) = (b:ℤ)*(b+1) := by
  induction b with
  | zero => simp
  | succ b ih => rw [sum_range_succ,mul_add,ih,Nat.cast_succ]; ring

theorem term (d e : ℕ) (he : e < 2*d+2) (m : ℤ) :
    8*(∑ s ∈ range d, ((s:ℤ)+1) * (if s < beta d e then m else 0)) =
      (((2:ℤ)*e-(↑(2*d+1:ℕ):ℤ))^2 - 1)*m := by
  have hb : beta d e ≤ d := by unfold beta; omega
  rw [← sum_subset (range_mono hb) (by
    intro s _ h; simp only [mem_range] at h; simp [h])]
  rw [sum_congr rfl (g := fun s : ℕ => ((s:ℤ)+1)*m) (fun s hs => by rw [if_pos (mem_range.mp hs)]),
    ← sum_mul]
  have t := triangle (beta d e)
  have z : (2*(beta d e : ℤ)+1)^2 = ((2:ℤ)*e-(↑(2*d+1:ℕ):ℤ))^2 := by
    rcases le_or_gt e d with h|h
    · rw [show 2*(beta d e : ℤ)+1 = -((2:ℤ)*e-(↑(2*d+1:ℕ):ℤ)) by unfold beta; omega, neg_sq]
    · rw [show 2*(beta d e : ℤ)+1 = (2:ℤ)*e-(↑(2*d+1:ℕ):ℤ) by unfold beta; omega]
  rw [← z]
  linear_combination 4*m*t

theorem eight (d : ℕ) (m : ℕ → ℤ) :
    8*variance d m = BipTable.eightVariance (2*d+1) m := by
  have p : Common.Parity.eps (2*d+1) = 1 := by unfold Common.Parity.eps; omega
  simp only [variance,marginal,mul_sum,BipTable.eightVariance,p]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  simpa only [mul_sum] using term d e (mem_range.mp he) (m e)

variable {a h d : ℕ} {Z : Type} [Field Z] [CharP Z 2] [Algebra F Z] [Infinite Z]
variable (B : B1 a h (2*d+1)) (v : O d)
variable (t : A (k a h) → Z) (u : O d → Z)
def degrees := w (D u ((cut B).cells.U t v))
def outer : ℤ := (cut B).count - (z (2*k a h) : ℤ)*z (2*d+1)
def surplus := outer B - variance d (degrees B v t u)

end
end Harborth.OddGrid
end

/-! ### Transfer -/
section
namespace Harborth.OddGrid
open Finset Harborth.Lists.Positive.Filtration Harborth.Formula
open Harborth.Common (F A)
open scoped Classical
noncomputable section
variable {a h n d : ℕ} {Z : Type} [Field Z] [CharP Z 2] [Algebra F Z] [Infinite Z]

abbrev total (B : B1 a h n) : ℕ := fullCount B
def gap (B : B1 a h n) : ℤ := (total B:ℤ) - H (2*a+1) (2*h+1) n

variable (B : B1 a h (2*d+1)) (v : O d)
variable (t : A (k a h) → Z) (u : O d → Z)

/-- Only the single choices and the last paired choice of (24) are needed. -/
def Stage : Prop := ∃ C : ℕ → ℤ,
    excess B + outer B - b0 B v - ∑ s ∈ range d, C s ≤ gap B ∧
    (∀ s < d, ∀ j ≤ min a h, C s ≤ r B v j + (j:ℤ)*marginal d (degrees B v t u) s) ∧
    (∀ s < d, C s ≤ (↑(min a h)+1)*marginal d (degrees B v t u) s)

omit [CharP Z 2] in
theorem transfer (hs : Stage B v t u) :
    excess B - price B v + surplus B v t u ≤ gap B := by
  obtain ⟨C,lb,single,paired⟩ := hs
  let J := min a h
  let m := degrees B v t u
  have cmp : ∑ s ∈ range d, C s ≤
      (∑ s ∈ range J, (r B v (s+1):ℤ)) + variance d m := by
    have sub : (range d).filter (· < J) ⊆ range J :=
      fun s hs => mem_range.mpr (mem_filter.mp hs).2
    have le := sum_le_sum_of_subset_of_nonneg (f := fun s => (r B v (s+1):ℤ)) sub
      (fun i _ _ => Int.natCast_nonneg _)
    refine le_trans ?_ (add_le_add_left le (variance d m))
    unfold variance
    rw [sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    by_cases hj : s < J
    · rw [if_pos hj]
      simpa only [Nat.cast_add,Nat.cast_one] using single s (mem_range.mp hs) (s+1) hj
    rw [if_neg hj,zero_add]
    have hn : 0 ≤ marginal d m s := by
      refine sum_nonneg fun e _ => ?_
      split
      · exact weight_nonneg u ((cut B).cells.U t v) e
      · exact le_rfl
    exact (paired s (mem_range.mp hs)).trans
      (mul_le_mul_of_nonneg_right (by unfold J at hj; omega) hn)
  unfold price surplus
  unfold J m at cmp
  omega

end
end Harborth.OddGrid
end

/-! ### Scalar -/
section
namespace Harborth.OddGrid
open Matrix Module
open Harborth.Common (F A)
noncomputable section
variable {a h n : ℕ}

variable (B : B1 a h n) (v : Fin n) {Z : Type} [Field Z] (φ : K a h →+* Z)
def upA (j : ℕ) := coeffs ((zeroA a h (a+1-j) (h-j)).map φ)
  ((test B v (a+1-j) (h-j) (a+j) (h+1+j)).map φ)
  ((zeroB a h (a+j) (h+1+j))ᵀ.map φ)
def upB (j : ℕ) := coeffs ((zeroB a h (a-j) (h+1-j)).map φ)
  ((test B v (a-j) (h+1-j) (a+1+j) (h+j)).map φ)
  ((zeroA a h (a+1+j) (h+j))ᵀ.map φ)

theorem dim_upA (j : ℕ) : finrank Z (upA B v φ j) = qA B v j :=
  extend_coeffs _ _ _ φ
theorem dim_upB (j : ℕ) : finrank Z (upB B v φ j) = qB B v j :=
  extend_coeffs _ _ _ φ

end
end Harborth.OddGrid
end
