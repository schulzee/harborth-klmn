import Even47Complement
import Even47Velocity
import EvenScalarWide

namespace Harborth.Even47.Compare
open Harborth.EvenStage Harborth.Paper2 Finset
noncomputable section
variable {a d : ℕ} {k : Type} [Field k] [CharP k 2] [Algebra F k]

theorem row_square (D : B1 a d) {u : A d → k} (hu : Function.Injective u)
    (r : A a) {f : Tri k (2*d)} (hs : Tri.Sym f) (hb : Wide.WideBound f) :
    row D u r (fun b t => (u b + u t) * Tri.value f (u b) (u t) ^ 2) =
      ∑ b, u b * (weight u b * Tri.value f (u b) (u b))^2 := by
  let g := fun b t => u b * Tri.value f (u b) (u t)^2
  have z : ∑ b, ∑ t, weight u b * weight u t * g b t = 0 := by
    simpa only [g,weight_eq,mul_assoc] using Wide.total_square hu hb
  have h : (fun b t => (u b + u t) * Tri.value f (u b) (u t) ^ 2) =
      fun b t => g b t + g t b := by
    funext b t
    unfold g
    rw [Tri.swap hs (u t) (u b),add_mul]
  rw [h,complement_zero D u r g z]
  exact sum_congr rfl fun i _ => by unfold g; ring

theorem row_diagonal (D : B1 a d) {u : A d → k} (hu : Function.Injective u)
    (hd : 0 < d) (ind : Tri.Independent u) (r : A a)
    {f : Tri k (2*d)} (hs : Tri.Sym f) (hb : Wide.WideBound f)
    (z : row D u r (fun b t => (u b + u t) * Tri.value f (u b) (u t) ^ 2) = 0) :
    ∀ v, Tri.value f v v = 0 := by
  rw [row_square D hu r hs hb] at z
  apply Wide.diagonal_polynomial hu (by omega) hb
  intro i
  obtain ⟨δ,hδ⟩ := ind i
  have diff := congrArg δ z
  simp only [map_sum,map_zero,δ.leibniz,EvenScalar.d_sq,hδ,smul_eq_mul,mul_zero,zero_add,
    mul_ite,mul_one,Finset.sum_ite_eq,Finset.mem_univ,if_true] at diff
  have ne : weight u i ≠ 0 := by rw [weight_eq]; exact lagWt_ne_zero hu i
  by_contra bad
  exact pow_ne_zero 2 (mul_ne_zero ne bad) diff

theorem independent_columns (a d : ℕ) : Tri.Independent (Even47.u (a:=a) (d:=d)) := by
  intro i
  let pos : A d → T a d ⊕ T a d := fun b => .inl (.inr b)
  obtain ⟨δ,hδ⟩ := velocity (fun t => if pos i = t then 1 else 0)
  refine ⟨δ,fun j => ?_⟩
  change δ (variableNode (pos j)) = _
  rw [hδ]
  simp [pos]

#print axioms row_square
#print axioms row_diagonal
#print axioms independent_columns
end
end Harborth.Even47.Compare
