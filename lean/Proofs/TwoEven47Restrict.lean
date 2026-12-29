import StripFormOrder
import Even47Table

namespace Harborth.TwoEven47
open Finset Harborth.BasePaper Harborth.BasePaper.Pencil Harborth.Upper Harborth.Ribbon
open Even47 (A T E F)
noncomputable section
variable {l m n a d : ℕ}

section
variable {ι : Type} [Fintype ι] (e : ι → Edge l m n)

def pad (x : ι → F) (j : Edge l m n) : F := ∑ i, if e i = j then x i else 0

theorem pad_sum (x : ι → F) (f : Edge l m n → F) :
    ∑ j, pad e x j * f j = ∑ i, x i * f (e i) := by
  simp only [pad,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

def Closed (x : ι → F) : Prop :=
  ∀ f : V l m n → F, ∑ i, x i * (f (PL.first (e i)) + f (PL.lastV (e i))) = 0

theorem pad_cycle {x : ι → F} (hx : Closed e x) : cycle PL.first PL.lastV (pad e x) := by
  intro v
  have h := hx (fun t => if t = v then 1 else 0)
  rw [← pad_sum e x (fun j => (if PL.first j = v then 1 else 0) +
    (if PL.lastV j = v then 1 else 0))] at h
  simpa [mul_add,mul_ite,sum_add_distrib] using h

theorem products (B : Strip.B1 F l m n) {x y : ι → F} (hx : Closed e x) (hy : Closed e y) :
    ∑ i, ∑ j, x i * y j * B.bit (e i) (e j) = 0 := by
  have h := B.products _ _ (pad_cycle e hx) (pad_cycle e hy)
  have bits : ∀ z : F, ZMod.castHom (dvd_refl 2) F z = z := by
    intro z
    rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide) z with g|g <;> simp [g]
  simp_rw [bits,mul_assoc,← mul_sum,pad_sum] at h
  simpa only [mul_assoc,mul_sum] using h
end

abbrev Table (a d n : ℕ) := Strip.B1 F (2*a) (2*d) n
variable (b : Fin n)
def embed : E a d → Edge (2*a) (2*d) n := Sum.elim Sum.inl (starC b)
def place : Even47.V a d → V (2*a) (2*d) n
  | none => .inr (.inr b)
  | some (.inl i) => .inl i
  | some (.inr j) => .inr (.inl j)

theorem embed_inj : Function.Injective (embed (a:=a) (d:=d) b) := by
  rintro (x|i|j) (y|r|s) <;> simp [embed,starC]

theorem embed_sep (i j : E a d) :
    Separate (embed b i) (embed b j) ↔ Disjoint (Even47.ends i) (Even47.ends j) := by
  rcases i with x|r|s <;> rcases j with y|p|q <;>
    simp [embed,starC,Separate,ends,Even47.ends,Finset.disjoint_left,ne_comm]

theorem embed_closed {x : E a d → F} (hx : Even47.boundary x = 0) : Closed (embed b) x := by
  intro f
  have eq (i : E a d) : f (PL.first (embed b i)) + f (PL.lastV (embed b i)) =
      ∑ v ∈ Even47.ends i, f (place b v) := by
    rcases i with y|r|s <;> simp [embed,starC,PL.first,PL.lastV,ends,Even47.ends,place,add_comm]
  have wide (i : E a d) : ∑ v ∈ Even47.ends i, x i * f (place b v) =
      ∑ v, if v ∈ Even47.ends i then x i * f (place b v) else 0 := by
    rw [← sum_filter]; simp
  simp_rw [eq,mul_sum,wide]
  rw [sum_comm]
  apply sum_eq_zero
  intro v _
  simpa only [Even47.boundary,sum_mul,ite_mul,Pi.zero_apply,zero_mul] using congrArg (· * f (place b v)) (congrFun hx v)

def grid (B : Table a d n) : Even47.B1 a d where
  R i j := B.bit (embed b i) (embed b j)
  diag _ := B.diag _
  incident i j h g := B.adj _ _ ((embed_inj b).ne h) (mt (embed_sep b i j).mp g)
  separate i j g := B.disjoint _ _ ((embed_sep b i j).mpr g)
  cycles _ _ hx hy := products _ B (embed_closed b hx) (embed_closed b hy)

#print axioms grid
end
end Harborth.TwoEven47
