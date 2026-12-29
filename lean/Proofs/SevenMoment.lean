import SevenMomentWeight
import SevenMomentTerm
namespace Harborth.BasePaper.Spoke.SevenMoment
open Harborth.BasePaper.Pencil Harborth.ParallelSmallOdd Harborth.Paper1 Coupled NoPole Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {d h n : ℕ}


def topTable (t : Col d → K) (u : Row → K) (H : K → K → K)
    (q e f : ℕ) (y : Pt d) (x : Col d) :=
  lagrangeWeight t x * W u * t x ^ e * lagrangeWeight t y.2 *
    (W u * (lagrangeWeight u y.1 * u y.1 ^ q)) * t y.2 ^ f *
    ((t x + t y.2) * H (t x) (t y.2))

def scaleH (z : Fr K) (q : ℕ) := z / (δ K ^ 7 * δ K ^ (1+q) * δ K)
lemma red_eq {z w : Fr K} {x : K} (h : Red z x) (hw : w = z) : Red w x := hw.symm ▸ h

variable [CharP K 2]
variable {G : Grid K 7 (2*d)} {U : MatrixU K 3 d h} {u : Row → K}
  {φ : K →+* Fr K} {z : Fr K} {H : K → K → K}
  (hs : ∀ i, φ (G.s i) = (δ K * cst K (u i))⁻¹)
  (ht : ∀ j, φ (G.t j) = cst K (G.t j))
  (hu : ∀ i, u i ≠ 0)
lemma colWeight (j : Col d) (hf : ∀ j, φ (G.t j) = cst K (G.t j)) :
    φ (den G.t j)⁻¹ = cst K (lagrangeWeight G.t j) := by
  simp only [wt_den,map_inv₀,den,map_prod,map_add,hf]

variable (poleRed : ∀ i j k, Red (z * φ (highest U 2 (G.t j) (G.t k) (G.s i)) * cst K (G.t j)^2 / δ K)
    ((G.t j + G.t k) * H (G.t j) (G.t k)))
include hs ht hu poleRed
set_option maxHeartbeats 1100000 in
lemma term_red (q e f : ℕ) (hq : q ≤ 5) (y : Pt d) (x : Col d) :
    Red (scaleH z q * φ (termTable G U e f (5-q) y (.inr x)))
      (topTable G.t u H q e f y x) := by
  obtain ⟨j,t⟩ := y
  have rh := terminalWeight φ u G.s hs hu G.t ht x
  have ch := (Red.const (W u)).mul (Red.const (lagrangeWeight u j * u j ^ q))
  have hz := ((((rh.mul ((Red.const (G.t x)).pow e)).mul (Red.const (lagrangeWeight G.t t))).mul
    ch).mul ((Red.const (G.t t)).pow f)).mul (poleRed j x t)
  refine red_eq hz ?_
  simp only [termTable,Grid.w,Sum.elim_inr,map_mul,map_pow,ht,colWeight (G:=G) _ ht,scaleH]
  have hw := rowPower φ u G.s hs hu j q hq
  have e' : cst K (W u) * cst K (lagrangeWeight u j * u j ^ q) =
      φ (den G.s j)⁻¹ * φ (G.s j) ^ (5-q) / δ K ^ (1+q) := by
    rw [hw]; field_simp [δ_ne]
  simp only [map_mul,map_pow] at e'
  rw [e',pow_add (cst K (G.t x))]
  field_simp [δ_ne]

theorem sevenmoment (D : TripArc.Stars 7 (2*d) (2*h+1))
    (terms : Terminal (a:=3) G D U 2)
    (vert : ∀ i j k, highest U 2 (G.s j) (G.t k) (G.s i) = 0)
    (k : Row) (b : Col d) : Moments u G.t (ribbon D K) k H := by
  intro e f he hf
  let q := 0
  have hq : q ≤ 5 := by decide
  have h0 := terminal G D U terms vert k b e f (5-q) he hf (by omega)
  have h1 : Red (scaleH z q * φ (∑ y : Pt d, ∑ j, termTable G U e f (5-q) y (.inr j) *
      ribbon D K k j y.1 y.2)) (∑ y : Pt d, ∑ j, topTable G.t u H q e f y j *
      ribbon D K k j y.1 y.2) := by
    simp only [map_sum,mul_sum]
    refine Red.sum fun y => Red.sum fun j => ?_
    rw [map_mul,← mul_assoc,fixed D φ]
    exact (term_red hs ht hu poleRed q e f hq y j).mul (Red.const _)
  have hz := h1.at_zero (by rw [h0,map_zero,mul_zero])
  apply mul_left_cancel₀ (pow_ne_zero 2 (W_ne hu))
  rw [mul_zero]
  rw [← hz,Fintype.sum_prod_type]
  simp only [VV,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [topTable,q,pow_zero]
  ring

#print axioms sevenmoment
#print axioms difference
end
end Harborth.BasePaper.Spoke.SevenMoment
