import FourColumnBoundaryWeight
import FourColumnBoundaryTerm
namespace Harborth.BasePaper.Spoke.Four
open Harborth.BasePaper.Spoke.NoPole Harborth.BasePaper.Pencil Harborth.ParallelSmallOdd
open Harborth.Paper1 Harborth.FourColumn Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {a n : ℕ}
variable {h : ℕ} {U : I a h → I a h → K} {G : Grid K (2*a+1) 4} {u : Fin 4 → K}
  {φ : K →+* Fr K} {c : Fr K} {P : Coefs K a} {J : NoPole.Tensor K a 2}
  (A : Reduced U G.s G.t u φ c P J)

def topTable (s : Fin (2*a+1) → K) (u : Fin 4 → K) (J : NoPole.Tensor K a 2)
    (q e f : ℕ) (y : Pt (2*a+1)) : Port4 (2*a+1) → K
  | .inl r => lagrangeWeight s r * W u * s r ^ e * lagrangeWeight s y.1 *
      (W u * (lagrangeWeight u y.2 * u y.2 ^ q)) * s y.1 ^ f * topH s J r y.1
  | .inr _ => 0

lemma flow_top (s : Fin (2*a+1) → K) (u : Fin 4 → K) (R : R4 K (2*a+1))
    (J : NoPole.Tensor K a 2) (i k) (q e f : ℕ) :
    flow R i k (topTable s u J q e f) =
      W u ^ 2 * L s u R k (fun r _ t => topH s J r t) q e f := by
  rw [flow_col _ _ _ _ (by intros; rfl)]
  simp only [L,topTable,mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
  ring

def scaleH (c : Fr K) (q : ℕ) := c / (δ K ^ 4 * δ K ^ (1+q) * δ K)

lemma red_eq {z w : Fr K} {x : K} (h : Red z x) (hw : w = z) : Red w x := hw.symm ▸ h

variable [CharP K 2]
include A
set_option maxHeartbeats 1100000 in
lemma term_red (hu : ∀ i, u i ≠ 0) (inj : Function.Injective u) (low : Low J)
    (hs : ∀ r, G.s r ≠ 0) (q e f : ℕ) (hq : q ≤ 2)
    (y : Pt (2*a+1)) (v : Port4 (2*a+1)) :
    Red (scaleH c q * φ (termTable G U e (2-q) f y v)) (topTable G.s u J q e f y v) := by
  obtain ⟨t,j⟩ := y
  rcases v with r|i
  · have rh := terminalWeight φ u G.t A.cols hu G.s A.rows r
    have ch := (Red.const (W u)).mul (Red.const (lagrangeWeight u j * u j ^ q))
    have z := ((((rh.mul ((Red.const (G.s r)).pow e)).mul (Red.const (lagrangeWeight G.s t))).mul
      ch).mul ((Red.const (G.s t)).pow f)).mul (red_pole A inj low hs r j t)
    refine red_eq z ?_
    simp only [termTable,Grid.w,Sum.elim_inl,map_mul,map_pow,A.rows,rowWeight A,scaleH]
    have hw := colPower A hu j q hq
    have e' : cst K (W u) * cst K (lagrangeWeight u j * u j ^ q) =
        φ (den G.t j)⁻¹ * φ (G.t j) ^ (2-q) / δ K ^ (1+q) := by
      rw [hw]; field_simp [δ_ne]
    simp only [map_mul,map_pow] at e'
    rw [e',pow_succ (cst K (G.s r))]
    field_simp [δ_ne]
  · simp only [termTable,Grid.w,Sum.elim_inr,A.vert,mul_zero,map_zero,topTable]
    exact Red.zero


theorem boundary_top (D : TripArc.Stars (2*a+1) 4 (2*h+1))
    (terms : Coupled.Terminal G D U 1) (sup : Supported U)
    (ht : ∀ i, G.t i ≠ 0) (hu : ∀ i, u i ≠ 0) (inj : Function.Injective u) (low : Low J)
    (hs : ∀ r, G.s r ≠ 0) (k : Fin 4) (q e f : ℕ) (hq : q ≤ 2) (he : e < a) (hf : f < a) :
    L G.s u (ribbon D K) k (fun r _ t => topH G.s J r t) q e f = 0 := by
  let i : Fin (2*a+1) := ⟨0,by omega⟩
  have h := fill_terminal G D U ht sup terms i k e (2-q) f he (by omega) hf
  have z := flow_red D φ (scaleH c q) i k _ _ (term_red A hu inj low hs q e f hq) h
  rw [flow_top] at z
  exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ (W_ne hu))

#print axioms boundary_top
end
end Harborth.BasePaper.Spoke.Four
