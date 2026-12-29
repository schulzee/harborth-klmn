import SpokeBasis
namespace Harborth.BasePaper.Spoke
open Pencil Harborth.ParallelSmallOdd Polynomial
noncomputable section
variable {a d h : ℕ} {K : Type} [Field K]

def sp (i : Index a d h) (G : Grid K (2*a+1) (2*d)) (u : Fin (2*a+1) ⊕ Fin (2*d)) (z : K) : K[X] :=
  X ^ (i.k-h) * (1 + X*C z) ^
    (Sum.elim (fun _ => a+d-i.j+(i.j-d)) (fun _ => i.j-d) u : ℕ) *
    C (G.w u ^ i.j * z ^ i.k)

def gg (i : Index a d h) (x y : K) :=
  x ^ i.j * (y/x) ^ (i.j-d) * (y/x + 1) ^ i.k / (y/x + 1) ^ h

def gp (i : Index a d h) (x y : K) : K[X] := X ^ (h-i.k) * C (gg i x y)

def sample (G : Grid K (2*a+1) (2*d)) (z : Fin (2*h+1) → K) :
    Harborth.Upper.Edge (2*a+1) (2*d) (2*h+1) → Index a d h → K[X]
  | .inl (r,t), i => gp i (G.t t) (G.s r)
  | .inr (.inl (t,k)), i => sp i G (.inr t) (z k)
  | .inr (.inr (k,r)), i => sp i G (.inl r) (z k)

end
end Harborth.BasePaper.Spoke
