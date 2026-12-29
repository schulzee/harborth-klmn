import SpokeDeltaReduce
import SpokeNoPoleSample
namespace Harborth.BasePaper.Spoke.NoPole
open Harborth.BasePaper.Pencil Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {a d l m n : ℕ}
set_option maxHeartbeats 1700000
open Harborth.ParallelSmallOdd Harborth.Paper1
variable (φ : K →+* Fr K) {z : Fr K} {U V : Tensor K a d}


def Prim (z : Fr K) (U V : Tensor K a d) : Prop :=
  ∀ p q i j, Red (z * φ (U p q i j) / δ K ^ p.val / δ K ^ q.val)
    (V p.rev q.rev i j)

lemma primitive (ne : U ≠ 0) : ∃ z V, z ≠ 0 ∧ V ≠ 0 ∧ Prim φ z U V := by
  let I := Fin (d+1) × Fin (a+1)
  let A : I → I → Fr K := fun x y =>
    φ (U x.1 y.1 x.2 y.2) / δ K ^ x.1.val / δ K ^ y.1.val
  have nz : A ≠ 0 := by
    intro e
    apply ne
    funext p q i j
    have h := congrFun (congrFun e (p,i)) (q,j)
    simpa [A,div_eq_zero_iff,δ_ne] using h
  obtain ⟨B,c,hc,eq,p,q,h⟩ := Pencil.primitive_matrix A nz
  let W : Tensor K a d := fun p q i j => (B (p.rev,i) (q.rev,j)).eval 0
  refine ⟨c,W,hc,?_,?_⟩
  · intro t
    apply h
    have e := congrFun (congrFun (congrFun (congrFun t p.1.rev) q.1.rev) p.2) q.2
    simpa [W,coeff_zero_eq_eval_zero] using e
  · intro p q i j
    have t := Red.poly (B (p,i) (q,j))
    have e : inc K (B (p,i) (q,j)) = c * A (p,i) (q,j) := eq _ _
    rw [e] at t
    simpa only [A,W,Fin.rev_rev,mul_div_assoc] using t

lemma expand (U : Tensor K a d) (x y X Y : K) :
    ev _ y Y (sample U x X) =
      ∑ p, ∑ q, ∑ i, ∑ j, (x^p.val * X^q.val) * U p q i j * y^i.val * Y^j.val := by
  simp only [sample,map_sum,map_smul,smul_eq_mul,ev_apply,evalBiv,mul_sum,mul_assoc]

lemma reverse_sum {M : Type} [AddCommMonoid M] (f : Fin (d+1) → M) :
    ∑ p : Fin (d+1), f p.rev = ∑ p, f p := Equiv.sum_comp Fin.revPerm f

#print axioms primitive
end
end Harborth.BasePaper.Spoke.NoPole
