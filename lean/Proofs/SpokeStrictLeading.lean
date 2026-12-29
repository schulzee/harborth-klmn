import SpokeStrict
import SpokeZeroLeading
namespace Harborth.BasePaper.Spoke
open Polynomial Finset Harborth.ParallelSmallOdd Pencil
noncomputable section
variable {a d h m n : ℕ} {K : Type} [Field K]
variable (G : Grid K (2*a+1) (2*d)) (z : Fin (2*h+1) → K)
    (D : TripArc.Stars (2*a+1) (2*d) (2*h+1))
    (F : PolyMat K a d h)

def Vanish : Prop := ∀ e f, Meets D e f →
  ∑ i, ∑ j, F i j * sample G z e i * sample G z f j = 0

theorem grid_lead (van : Vanish G z D F) (n : ℕ) (v w : Fin (2*a+1) × Fin (2*d))
    (hv : Meets D (.inl v) (.inl w)) :
    ∑ p, ∑ q, U F n p q * gg p (G.t v.2) (G.s v.1) * gg q (G.t w.2) (G.s w.1) = 0 := by
  have eq := congrArg (fun f : K[X] => f.coeff n) (van _ _ hv)
  simp only [finsetSum_coeff,coeff_zero] at eq
  refine Eq.trans ?_ eq
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  change _ = (F p q * gp p (G.t v.2) (G.s v.1) * gp q (G.t w.2) (G.s w.1)).coeff n
  unfold gp
  rw [show ∀ f x y : K[X], ∀ u v : ℕ,
      f * (X^u * x) * (X^v * y) = f * X^(u+v) * x * y from
      fun _ _ _ _ _ => by rw [pow_add]; ring,coeff_mul_C,coeff_mul_C,coeff_mul_X_pow']
  rfl

private lemma firstTerm (f g : K[X]) (m t : ℕ) (hf : ∀ j, f.coeff j ≠ 0 → m ≤ j + t) :
    (f * X^t * g).coeff m = (f * X^t).coeff m * g.coeff 0 := by
  rw [coeff_mul,sum_eq_single_of_mem (m,0) (show (m,0) ∈ HasAntidiagonal.antidiagonal m from HasAntidiagonal.mem_antidiagonal.mpr (by simp))]
  rintro ⟨j,k⟩ h ne
  have h' : j+k = m := HasAntidiagonal.mem_antidiagonal.mp h
  have hj : j < m := by by_contra e; apply ne; exact Prod.ext (by dsimp;omega) (by dsimp;omega)
  simp only [coeff_mul_X_pow']
  split
  · rw [show f.coeff (j-t) = 0 from by by_contra u; have := hf _ u; omega,zero_mul]
  exact zero_mul _

theorem spoke_lead (van : Vanish G z D F) (ord : Orders F m n) (i l u v)
    (hv : Meets D (starC i u) (starC l v)) :
    ∑ p, ∑ q, M F m p q * (G.w u ^ p.j * z i ^ p.k) * (G.w v ^ q.j * z l ^ q.k) = 0 := by
  have eq := congrArg (fun f : K[X] => f.coeff m) (van _ _ hv)
  simp only [finsetSum_coeff,coeff_zero,sample_spoke] at eq
  refine Eq.trans ?_ eq
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  unfold sp
  rw [show ∀ f x y c e : K[X], ∀ u v : ℕ,
      f * (X^u * x * c) * (X^v * y * e) = f * X^(u+v) * (x*c*(y*e)) from
      fun _ _ _ _ _ _ _ => by rw [pow_add]; ring,
    firstTerm _ _ _ _ (fun j nz => by have := ord.spoke p q j nz; omega),
    coeff_mul_X_pow',poly_const,poly_const,poly_const,(pow_linear _ _).1,(pow_linear _ _).1,
    coeff_C_zero,coeff_C_zero,one_mul,one_mul,mul_assoc (M F m p q)]
  rfl

#print axioms grid_lead
#print axioms spoke_lead
end
end Harborth.BasePaper.Spoke
