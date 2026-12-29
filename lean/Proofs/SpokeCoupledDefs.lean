import SpokeBasisPoly
namespace Harborth.BasePaper.Spoke.Coupled
open Harborth.ParallelSmallOdd Finset Polynomial
noncomputable section
variable {K : Type} [Field K] {a d h : ℕ}

abbrev Cell (a d : ℕ) := Fin (2*a+1) × Fin (2*d)
abbrev Term (a d : ℕ) := Grid.Term (2*a+1) (2*d)
def jet (N : ℕ) (x : K) : K[X] := ∑ i ∈ range (N+1), X^i * C (x^i)
variable (G : Grid K (2*a+1) (2*d))

def baseJet (N : ℕ) (i : Fin (2*a+1)) (j : Fin (2*d)) :=
  C (G.base i j) * jet N (G.t j / (G.t j + G.s i))

def ret (N ax ay j : ℕ) (p : Cell a d) :=
  baseJet G N p.1 p.2 * C (G.t p.2 ^ (ax + min j d) * G.s p.1 ^ (ay + (j-d)))

def weight (N ax ay : ℕ) : Term a d → K[X]
  | .inl i => (jet N 1)^(a+d) * ∑ t, ret G N ax ay 0 (i,t)
  | .inr t => ∑ i, ret G N ax ay 0 (i,t)

def face (j : ℕ) (u : Term a d) : K[X] :=
  (1+X) ^ (Sum.elim (fun _ => a+d-j+(j-d)) (fun _ => j-d) u : ℕ) *
    C (G.w u ^ j)

def moving (N ax ay j n : ℕ) (u : Term a d) :=
  (weight G N ax ay u * face G j u).coeff n

def chain (N ax ay j n : ℕ) (k : Fin (2*h+1)) :
    Harborth.Upper.Edge (2*a+1) (2*d) (2*h+1) → K
  | .inl p => (ret G N ax ay j p).coeff n
  | .inr (.inl (t,r)) => if r = k then moving G N ax ay j n (.inr t) else 0
  | .inr (.inr (r,i)) => if r = k then moving G N ax ay j n (.inl i) else 0

end
end Harborth.BasePaper.Spoke.Coupled
