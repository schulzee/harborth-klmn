import StripDefs
import ResidueDoubleBasics

/-! Card 120, Theorem 2. The three pencils are Y=s, X=t, X+Y=w. -/
namespace Harborth.BasePaper.Pencil.Strip.Parallel
open Harborth.Upper Harborth.Ribbon Harborth.Collision Harborth.ResidueDouble Finset
noncomputable section
variable {K : Type} [Field K] {l m n a b c : ℕ}

structure Labels (K : Type) [Field K] (l m n : ℕ) where
  s : Fin l → K
  t : Fin m → K
  w : Fin n → K
  hs : Function.Injective s
  ht : Function.Injective t
  hw : Function.Injective w
  triple : ∀ i j k, s i + t j ≠ w k

structure Form (K : Type) [Field K] (l m n : ℕ) where
  matrix : Edge l m n → Edge l m n → K
  ortho : ∀ Ψ : Edge l m n → Edge l m n → K,
    (∀ e, cycle PL.first PL.lastV (Ψ e)) →
    (∀ d, cycle PL.first PL.lastV (fun e => Ψ e d)) →
    ∑ e, ∑ d, Ψ e d * matrix e d = 0
  ord : Fin n → (Fin l ⊕ Fin m) ≃ Fin (l+m)
  order : ∀ k i j, i ≠ j → matrix (starC k i) (starC k j) =
    if ord k i < ord k j then 1 else 0

variable (L : Labels K l m n) (R : Form K l m n)

def pt : Edge l m n → K × K
  | .inl (i,j) => (L.t j,L.s i)
  | .inr (.inl (j,k)) => (L.t j,L.t j + L.w k)
  | .inr (.inr (k,i)) => (L.s i + L.w k,L.s i)

def nodeA (i : Fin l) := Sum.elim L.t (fun k => L.s i + L.w k)
def nodeB (j : Fin m) := Sum.elim L.s (fun k => L.t j + L.w k)
def nodeC (k : Fin n) := Sum.elim (fun i => L.s i + L.w k) L.t

def denom : Edge l m n → K
  | .inl (i,j) => den L.s i * den L.t j * ∏ k, (L.s i + L.t j + L.w k)
  | .inr (.inl (j,k)) => den L.t j * den L.w k * ∏ i, (L.s i + L.t j + L.w k)
  | .inr (.inr (k,i)) => den L.s i * den L.w k * ∏ j, (L.s i + L.t j + L.w k)

def wt (e) := (denom L e)⁻¹

def Box (a b c : ℕ) (f : K × K → K) :=
  (∀ y, Deg (b+c) (fun x => f (x,y))) ∧
  (∀ x, Deg (a+c) (fun y => f (x,y))) ∧
  ∀ z, Deg (a+b) (fun x => f (x,x+z))

def Support (a b c : ℕ) (Q : Collision.Poly K) :=
  (∀ q, Box a b c (fun p => value Q p q)) ∧ ∀ p, Box a b c (value Q p)

open MvPolynomial in
def δZ (K : Type) [Field K] : Collision.Poly K := MvPolynomial.X 0 + MvPolynomial.X 1 + (MvPolynomial.X 2 + MvPolynomial.X 3)

def Hit (e f) := ¬ Separate e f ∨ R.matrix e f ≠ 0
def Contact (Q : Collision.Poly K) := ∀ e f, Hit R e f → value Q (pt L e) (pt L f) = 0
def Ker (a b c : ℕ) (Q : Collision.Poly K) :=
  Support a b c Q ∧ Alternating Q ∧ Contact L R Q

end
end Harborth.BasePaper.Pencil.Strip.Parallel
