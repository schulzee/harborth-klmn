import SpokeStrictMixed
import SpokeStrictLeading
import SpokeBalance
/-! Summing the coefficient equations against both orientations of
the ribbon, with a fixed shift e on the grid factor. -/
namespace Harborth.BasePaper.Spoke
open Polynomial Finset Harborth.ParallelSmallOdd Pencil Coupled
noncomputable section
variable {a d h m n : ℕ} {K : Type} [Field K] [CharP K 2]
variable (G : Grid K (2*a+1) (2*d)) (z : Fin (2*h+1) → K)
    (D : TripArc.Stars (2*a+1) (2*d) (2*h+1))
    (F : PolyMat K a d h)

def turn (rev : Bool) (i : Fin (2*h+1)) (u : Term a d) (v : Cell a d) : K :=
  if rev then D.matrix K (.inl v) (starC i u) else D.matrix K (starC i u) (.inl v)

theorem turn_meet (rev : Bool) (i : Fin (2*h+1)) (u : Term a d) (v : Cell a d)
    (h : turn D rev i u v ≠ (0:K)) : Meets D (starC i u) (.inl v) := by
  by_cases x : Harborth.Upper.Separate (starC i u) (.inl v)
  · right
    intro w
    apply h
    have y : Harborth.Upper.Separate (.inl v) (starC i u) :=
      ⟨x.1.symm,x.2.2.1.symm,x.2.1.symm,x.2.2.2.symm⟩
    rw [turn,D.matrix_free x,D.matrix_free y,D.wt_symm (.inl v),w,Nat.cast_zero,ite_self]
  exact .inl x

def crossForm (rev : Bool) (i : Fin (2*h+1)) (N ax ay β e : ℕ)
    (p q : Index a d h) (l : ℕ) :=
  ∑ u, ∑ v : Cell a d, moving G N ax ay p.j l u * shifted G q β e v.1 v.2 *
    turn D rev i u v

def raw (rev : Bool) (i : Fin (2*h+1)) (N ax ay β e : ℕ)
    (p q : Index a d h) (t : ℕ) :=
  if t + (p.k-h) + (h-q.k) ≤ N then
    (F p q).coeff t * z i ^ (p.k + (N-(t+(p.k-h)+(h-q.k)))) *
      crossForm G D rev i N ax ay β e p q (N-(t+(p.k-h)+(h-q.k)))
  else 0

omit [CharP K 2] in
private theorem swap_sums {I J A B : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    (N : ℕ) (f : I → J → ℕ → A → B → K) :
    (∑ i, ∑ j, ∑ t ∈ range (N+1), ∑ u, ∑ v, f i j t u v) =
    ∑ u, ∑ v, ∑ i, ∑ j, ∑ t ∈ range (N+1), f i j t u v := by
  simpa only [Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range] using
    (Finset.sum_comm (s:=univ) (t:=univ)
      (f:=fun (p : I × J × Fin (N+1)) (q : A × B) => f p.1 p.2.1 p.2.2 q.1 q.2))

theorem raw_zero (van : Vanish G z D F) (rev : Bool) (i : Fin (2*h+1)) (N ax ay β e : ℕ) :
    ∑ p, ∑ q, ∑ t ∈ range (N+1), raw G z D F rev i N ax ay β e p q t = 0 := by
  simp only [raw,crossForm,mul_sum,Finset.ite_sum_zero]
  rw [swap_sums]
  refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
  by_cases h0 : turn D rev i u v = (0:K)
  · simp [h0]
  have eq := van _ _ (turn_meet D _ _ _ _ h0)
  have c := congrArg (fun f : K[X] =>
    (f * (weight G N ax ay u).comp (X * C (z i))).coeff N) eq
  simp only [zero_mul,coeff_zero,sum_mul,finsetSum_coeff,sample_spoke,sample_grid,mixed_coeff] at c
  let b := G.base v.1 v.2 * Grid.lift (d-1) β (G.t v.2) (G.s v.1) *
    (G.t v.2 / (G.t v.2 + G.s v.1))^e * turn D rev i u v
  refine Eq.trans ?_ ((congrArg (· * b) c).trans (zero_mul _))
  simp only [sum_mul]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun t _ => ?_
  split
  · simp only [shifted,b]; ring
  simp

#print axioms raw_zero
end
end Harborth.BasePaper.Spoke
