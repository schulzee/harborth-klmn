import TwoEven47GridLabels
namespace Harborth.TwoEven47.Special
open Even47 Finset Matrix Module LinearMap Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift
open Harborth.ThreeOdd47.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

variable (z : T a d → Ext a d)
def mat (D : B1 a d) (j : ℕ) : Matrix (Tests a d j) (Box a d j) (Ext a d) :=
  Matrix.of fun h i =>
    ∑ p : A a, ∑ q : A d, ∑ t : T a d,
      weight (emb a d ∘ s) p * weight (emb a d ∘ u) q * weight z t *
      emb a d (algebraMap F (K a d) (D.R (.inl (p,q)) (.inr t))) *
      emb a d (s p) ^ (h.1.val + i.1.val) * emb a d (u q) ^ (h.2.1.val + i.2.1.val) *
      z t ^ (h.2.2.val + i.2.2.val)

/-- Each row imposes zero on one coefficient of the unassigned variable. -/
def eqA (j : ℕ) : Matrix (A a × Fin (d-j)) (Box a d j) (Ext a d) :=
  Matrix.of fun r i => if r.2 = i.2.1 then
    emb a d (s r.1) ^ i.1.val * z (.inl r.1) ^ i.2.2.val else 0

def eqB (j : ℕ) : Matrix (A d × Fin (a-j)) (Box a d j) (Ext a d) :=
  Matrix.of fun r i => if r.2 = i.1 then
    emb a d (u r.1) ^ i.2.1.val * z (.inr r.1) ^ i.2.2.val else 0

def rhsA' (j : ℕ) : Matrix (Tests a d j) (Fin (a+j) × A d) (Ext a d) :=
  Matrix.of fun h r => if h.1 = r.1 then
    emb a d (u r.2) ^ h.2.1.val * z (.inr r.2) ^ h.2.2.val else 0

def rhsB' (j : ℕ) : Matrix (Tests a d j) (Fin (d+j) × A a) (Ext a d) :=
  Matrix.of fun h r => if h.2.1 = r.1 then
    emb a d (s r.2) ^ h.1.val * z (.inl r.2) ^ h.2.2.val else 0


theorem gs (p : A a) : Good (inclusion a d) (hom z) (s p) (emb a d (s p)) :=
  goodNode z (.inl (.inl p))
theorem gu (q : A d) : Good (inclusion a d) (hom z) (u q) (emb a d (u q)) :=
  goodNode z (.inl (.inr q))
theorem gl (t : T a d) : Good (inclusion a d) (hom z) (lam t) (z t) :=
  goodNode z (.inr t)
theorem gf (x : F) : Good (inclusion a d) (hom z)
    (algebraMap F (K a d) x) (emb a d (algebraMap F (K a d) x)) := by
  rcases (show ∀ r : F, r = 0 ∨ r = 1 by decide) x with rfl|rfl
  · rw [map_zero,map_zero]; exact Good.zero
  rw [map_one,map_one]; exact Good.one

theorem gm (D : B1 a d) (hz : Function.Injective z) (h i) :
    Good (inclusion a d) (hom z) (moments D j h i) (mat z D j h i) := by
  simp only [moments,mat,of_apply]
  refine Good.sum _ fun p => Good.sum _ fun q => Good.sum _ fun t => ?_
  have α := Good.weight (inject a d) (gs z) ((emb a d).injective.comp s_injective) p
  have β := Good.weight (inject a d) (gu z) ((emb a d).injective.comp u_injective) q
  have γ := Good.weight (inject a d) (gl z) hz t
  exact ((((((α.mul β).mul γ).mul (gf z _)).mul
    ((gs z _).pow _)).mul ((gu z _).pow _)).mul ((gl z _).pow _))

#print axioms gm
end
end Harborth.TwoEven47.Special
