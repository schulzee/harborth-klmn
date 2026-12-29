import ThreeOdd47LiftMatrix

namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Even47 (F weight)
open Harborth.EvenStage.OrderOne.Shift Harborth.SplitAll Harborth.Even47.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

abbrev Ring (a b : ℕ) := MvPolynomial (T a b ⊕ T a b) F
def hom (z : T a b → Ext a b) : Ring a b →+* Ext a b :=
  (MvPolynomial.aeval (R:=F) (Sum.elim (fun i => emb a b (node (.inl i))) z)).toRingHom

def evalA (z : T a b → Ext a b) (l m : ℕ) :
    Matrix (O a × Fin m) (Box l m (a+b+1)) (Ext a b) :=
  Matrix.of fun r f => if r.2 = f.2.1 then
    emb a b (x r.1) ^ f.1.val * z (.inl r.1) ^ f.2.2.val else 0

def evalB (z : T a b → Ext a b) (l m : ℕ) :
    Matrix (O b × Fin l) (Box l m (a+b+1)) (Ext a b) :=
  Matrix.of fun r f => if r.2 = f.1 then
    emb a b (y r.1) ^ f.2.1.val * z (.inr r.1) ^ f.2.2.val else 0

def moment (G : B1 a b 1) (z : T a b → Ext a b) (l m L N : ℕ) :
    Matrix (Box L N (a+b+1)) (Box l m (a+b+1)) (Ext a b) :=
  Matrix.of fun g f => ∑ p : O a, ∑ q : O b, ∑ t : T a b,
    weight (emb a b ∘ x) p * weight (emb a b ∘ y) q * weight z t * emb a b (mask G 0 p q t) *
    emb a b (x p) ^ (f.1.val+g.1.val) * emb a b (y q) ^ (f.2.1.val+g.2.1.val) *
    z t ^ (f.2.2.val+g.2.2.val)

def spaceA (G : B1 a b 1) (j : ℕ) := coeffs
  (evalA (labA (a:=a) (b:=b)) (a+1-j) (b-j))
  (moment G labA (a+1-j) (b-j) (a+j) (b+1+j))
  (evalB labA (a+j) (b+1+j))ᵀ
def spaceB (G : B1 a b 1) (j : ℕ) := coeffs
  (evalB (labB (a:=a) (b:=b)) (a-j) (b+1-j))
  (moment G labB (a-j) (b+1-j) (a+1+j) (b+j))
  (evalA labB (a+1+j) (b+j))ᵀ

def limA (G : B1 a b 1) (j : ℕ) := reduced a (fun i => i.2.2.val) (spaceA G j)
def limB (G : B1 a b 1) (j : ℕ) := reduced b (fun i => i.2.2.val) (spaceB G j)

abbrev incR (a b : ℕ) : Ring a b →+* K a b := algebraMap _ _
theorem incR_inj (a b : ℕ) : Function.Injective (incR a b) := IsFractionRing.injective _ _
variable (z : T a b → Ext a b)
theorem x_good (p : O a) : Good (incR a b) (hom z) (x p) (emb a b (x p)) := by
  have h := Good.image (incR a b) (hom z) (MvPolynomial.X (.inl (.inl p)))
  unfold hom at *
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X] at h
  exact h

theorem y_good (p : O b) : Good (incR a b) (hom z) (y p) (emb a b (y p)) := by
  have h := Good.image (incR a b) (hom z) (MvPolynomial.X (.inl (.inr p)))
  unfold hom at *
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X] at h
  exact h

theorem lam_good (p : T a b) : Good (incR a b) (hom z) (lam p) (z p) := by
  have h := Good.image (incR a b) (hom z) (MvPolynomial.X (.inr p))
  unfold hom at *
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X] at h
  exact h

theorem mask_good (G : B1 a b 1) (p : O a) (q : O b) (t : T a b) :
    Good (incR a b) (hom z) (mask G 0 p q t) (emb a b (mask G 0 p q t)) := by
  unfold mask
  generalize G.bit _ _ = v
  rcases (show ∀ v : F, v = 0 ∨ v = 1 by decide) v with rfl|rfl
  · rw [map_zero,map_zero];exact Good.zero
  rw [map_one,map_one];exact Good.one

theorem goodA (r f) : Good (incR a b) (hom z) (zeroA a b l m r f) (evalA z l m r f) := by
  simp only [zeroA,evalA,of_apply]
  split
  · exact ((x_good z _).pow _).mul ((lam_good z _).pow _)
  exact Good.zero

theorem goodB (r f) : Good (incR a b) (hom z) (zeroB a b l m r f) (evalB z l m r f) := by
  simp only [zeroB,evalB,of_apply]
  split
  · exact ((y_good z _).pow _).mul ((lam_good z _).pow _)
  exact Good.zero

theorem goodM (G : B1 a b 1) (hz : Function.Injective z) (g f) :
    Good (incR a b) (hom z) (test G 0 l m L N g f) (moment G z l m L N g f) := by
  simp only [test,moment,of_apply]
  refine Good.sum _ fun p => Good.sum _ fun q => Good.sum _ fun t => ?_
  have l₁ := Good.weight (incR_inj a b) (x_good z) ((emb a b).injective.comp xin) p
  have l₂ := Good.weight (incR_inj a b) (y_good z) ((emb a b).injective.comp yin) q
  have l₃ := Good.weight (incR_inj a b) (lam_good z) hz t
  exact ((((((l₁.mul l₂).mul l₃).mul (mask_good z G p q t)).mul
    ((x_good z _).pow _)).mul ((y_good z _).pow _)).mul ((lam_good z _).pow _))

#print axioms goodM

