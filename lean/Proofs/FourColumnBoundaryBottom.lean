import FourColumnBoundaryGrid
import FourColumnBoundaryTop

namespace Harborth.BasePaper.Spoke.Four
open Harborth.BasePaper.Spoke.NoPole Harborth.BasePaper.Pencil Harborth.ParallelSmallOdd
open Harborth.Paper1 Harborth.FourColumn Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {a n : ℕ}
variable {h : ℕ} {U : I a h → I a h → K} {G : Grid K (2*a+1) 4} {u : Fin 4 → K}
  {φ : K →+* Fr K} {c : Fr K} {P : Coefs K a} {J : NoPole.Tensor K a 2}
  (A : Reduced U G.s G.t u φ c P J)

open Harborth.EvenStage

def piece (G : Grid K (2*a+1) 4) (q e : ℕ) (r j) :=
  G.base r j * G.t j ^ (1-q) * G.s r ^ e

def scale (u : Fin 4 → K) (q : ℕ) := δ K ^ (3+q) * cst K (W u)
def scaleG (u : Fin 4 → K) (c : Fr K) (q : ℕ) := c / (scale u 1 * scale u q)

lemma scale_ne (hu : ∀ i, u i ≠ 0) (q : ℕ) : scale u q ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ δ_ne) ((_root_.map_ne_zero _).mpr (W_ne hu))

include A in
lemma grid_red (r i t j) :
    Red (c * cst K (u i)^2 * cst K (u j)^2 * Z (u i) (G.s r) * Z (u j) (G.s t) *
      φ (gridVal U (G.t i) (G.s r) (G.t j) (G.s t)))
      ((u i+u j) * atGrid G.s u J r i t j) := by
  unfold Z atGrid
  rw [← A.grid r i t j,← A.initial r i t j]
  exact Red.sum fun p => ((Red.const (u i)).pow p.val).mul (Red.poly _)

variable [CharP K 2]
include A

lemma piece_eq (hu : ∀ i, u i ≠ 0) (r j) (q e : ℕ) (hq : q ≤ 1) :
    φ (piece G q e r j) = scale u q * cst K (mon G.s u q e r j) *
      cst K (u j)^2 / Z (u j) (G.s r) := by
  have e' : φ (piece G q e r j) =
      φ (den G.s r)⁻¹ * φ (G.s r) ^ e *
        (φ (den G.t j)⁻¹ * φ (G.t j) ^ (1-q) * φ (G.t j + G.s r)⁻¹) := by
    simp only [piece,Grid.base,map_mul,map_pow]
    ring
  rw [e',gridFactor A hu j r q hq,rowWeight A,A.rows]
  unfold scale mon
  simp only [map_mul,map_pow]
  ring

omit A [CharP K 2] in
lemma normalize_mul (c a b x y u v z w M : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hz : z ≠ 0) (hw : w ≠ 0) :
    c/(a*b) * (a*x*u^2/z * (b*y*v^2/w) * M) =
      x * y * (c*u^2*v^2*z*w*M) / (z^2*w^2) := by field_simp

def reducedGrid (s : Fin (2*a+1) → K) (u : Fin 4 → K) (J : NoPole.Tensor K a 2)
    (q e f : ℕ) (y x : Pt (2*a+1)) :=
  mon s u 1 e x.1 x.2 * mon s u q f y.1 y.2 * ((u x.2 + u y.2) * atGrid s u J x.1 x.2 y.1 y.2)

lemma grid_limit (hu : ∀ i, u i ≠ 0) (q e f : ℕ) (hq : q ≤ 1) (y x : Pt (2*a+1)) :
    Red (scaleG u c q * φ (gridTable G U e (1-q) f y x)) (reducedGrid G.s u J q e f y x) := by
  obtain ⟨r,i⟩ := x
  obtain ⟨t,j⟩ := y
  have eq : gridTable G U e (1-q) f (t,j) (r,i) =
      piece G 1 e r i * piece G q f t j * gridVal U (G.t i) (G.s r) (G.t j) (G.s t) := by
    simp only [gridTable,piece,Nat.sub_self,pow_zero]
    ring
  rw [eq,map_mul,map_mul,piece_eq A hu r i 1 e (by decide),piece_eq A hu t j q f hq,
    scaleG,normalize_mul _ _ _ _ _ _ _ _ _ _ (scale_ne hu _) (scale_ne hu _) (Z_ne _ _) (Z_ne _ _)]
  have z := ((Red.const (mon G.s u 1 e r i)).mul (Red.const (mon G.s u q f t j))).mul
    (grid_red A r i t j)
  simpa [reducedGrid] using z.div
    (((Z_red (u i) (G.s r)).pow 2).mul ((Z_red (u j) (G.s t)).pow 2)) (by simp)

#print axioms grid_limit
end
end Harborth.BasePaper.Spoke.Four
