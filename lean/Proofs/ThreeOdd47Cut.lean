import ThreeOdd47Grid
import Even47Variance

/-! The merged grid is an even-by-odd bipartite table. Transfer the binary
cycle identity before extending scalars. -/
namespace Harborth.ThreeOdd47
open Finset Harborth.BasePaper Harborth.BasePaper.Pencil Harborth.Upper Harborth.Ribbon
open Harborth.Even47 (F A BipTable)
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

def place (p : A (k a h)) : V (2*a+1) (2*h+1) n :=
  Sum.elim Sum.inl (fun i => .inr (.inl i)) (ix a h p)
def out (i : Fin n) : V (2*a+1) (2*h+1) n := .inr (.inr i)

theorem at_ends (p : A (k a h)) (i : Fin n) (f : V (2*a+1) (2*h+1) n → F) :
    f (PL.first (edge (p,i))) + f (PL.lastV (edge (p,i))) = f (place p) + f (out i) := by
  unfold edge place
  cases ix a h p <;> simp [PL.first,PL.lastV,ends,starC,out,add_comm]

theorem pad_cycle (u : Merged a h n → F) (hr : ∀ p, ∑ i, u (p,i) = 0)
    (hc : ∀ i, ∑ p, u (p,i) = 0) : cycle PL.first PL.lastV (pad u) := by
  have z (f : V (2*a+1) (2*h+1) n → F) :
      ∑ e, pad u e * (f (PL.first e) + f (PL.lastV e)) = 0 := by
    rw [pad_sum,Fintype.sum_prod_type]
    simp only [at_ends,mul_add,sum_add_distrib]
    rw [sum_comm (f:=fun p i => u (p,i) * f (out i))]
    simp [← sum_mul,hr,hc]
  intro v
  simpa [mul_add,mul_ite,sum_add_distrib] using z (fun t => if t = v then 1 else 0)

theorem sep (p q : A (k a h)) (i j : Fin n) :
    Separate (edge (p,i)) (edge (q,j)) ↔ p ≠ q ∧ i ≠ j := by
  rw [← (ix a h).injective.ne_iff]
  unfold edge
  cases ix a h p <;> cases ix a h q <;> simp [Separate,starC,ends,and_comm]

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

#print axioms cut
end
end Harborth.ThreeOdd47
