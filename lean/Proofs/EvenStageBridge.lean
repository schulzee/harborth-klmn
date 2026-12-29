import EvenStageQuad
import EvenStageEndpoint

/-! The path side of the initial square and the tier-zero endpoint
condition of card 202, Lemma 5(a), for the original coefficient space. -/
namespace Harborth.EvenStage
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d L m n : ℕ}

def halfProd (J : Coeff K a d L) : Func K :=
  fun u s v y => y*(u+v)*eval J u s v y*halfEval J u s v y

def halfKey (J : Coeff K a d L) : Func K :=
  fun u s v y => (s+y)*(u+v)*eval J u s v y*halfEval J u s v y

def squareProd (J : Coeff K a d L) : Func K :=
  fun u s v y => s*(u+v)*eval J u s v y^2

lemma eval_swap (J : Coeff K a d L) (u s v y : K) :
    eval J v y u s = eval J u s v y := by
  rw [← half_sum,← half_sum,add_comm]

lemma half_prod_sum (J : Coeff K a d L) :
    halfProd J + flip (halfProd J) = halfKey J + squareProd J := by
  funext u s v y
  simp only [halfProd,flip,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,halfKey,squareProd]
  rw [eval_swap J u s v y,← half_sum J u s v y,CharTwo.add_sq]
  ring_nf
  simp [show (2:K) = 0 from by simpa using CharP.cast_eq_zero K 2]

namespace Data
variable (D : Data K m n)
def edges (J : Coeff K a d L) : EdgeArray K m n :=
  fun p q i j => D.lift p i q j * eval J (D.u i) (D.x p) (D.u j) (D.x q)

theorem root_binary (r : Fin m) (t : Fin n) (p i q j) :
    (D.along (root r t)).lift p i q j ^ 2 = (D.along (root r t)).lift p i q j := by
  have sq (p i) : D.matrix p i q j ^ 2 = D.matrix p i q j := by
    unfold matrix; split <;> simp
  simp only [along,replaceLift,lift_root,char2_sub_eq_add,CharTwo.add_sq,sq]

omit [CharP K 2] in
theorem square_quad (J : Coeff K a d L) (hb : ∀ p i q j, D.lift p i q j ^ 2 = D.lift p i q j) :
    initialSquare D.x D.u (D.edges J) = D.quad D.lift (squareProd J) := by
  simp only [initialSquare,quad,LinearMap.coe_mk,AddHom.coe_mk,factor,edges,mul_pow,
    hb,lagWt_eq_lagrangeWeight,squareProd]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem half_quad (J : Coeff K a d L) :
    D.quad D.lift (halfKey J) = D.halfTest J := by
  let W (w : Atom a d L) : Func K := fun u s v y =>
    (s+y)*(u+v)*eval J u s v y*(term w.val.1 u s * term w.val.2 v y)
  have shape : halfKey J = ∑ w, J w • W w := by
    funext u s v y
    simp only [halfKey,halfEval,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,W]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [shape,map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_smul,smul_eq_mul]
  apply congrArg (J w * ·)
  simp only [key,moment,strip,quad,LinearMap.coe_mk,AddHom.coe_mk,W,term,
    Finset.mul_sum,char2_sub_eq_add]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem gap_key (J : Coeff K a d L) (r t k l : ℕ) :
    gap (rawF D.x D.u (D.edges J)) k l (r+1) t +
    gap (rawF D.x D.u (D.edges J)) k l r (t+1) = D.key J r t k l := by
  simp only [gap,rawF,powerWeight,edges,lagWt_eq_lagrangeWeight,key,moment,strip,
    Finset.mul_sum,← Finset.sum_add_distrib,char2_sub_eq_add]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem tier_zero {J : Coeff K a d L} (hz : D.Keys 0 J) :
    tierZero a d (rawF D.x D.u (D.edges J)) := by
  intro k hk l hl r hr t ht
  rw [D.gap_key]
  exact hz 0 (by omega) r t k l (by omega) (by omega) (by omega) (by omega)

theorem path_square (D : Data K (2*a) (2*d)) (r : Fin (2*a)) (t : Fin (2*d))
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {J : Coeff K a d L} (hJ : J ∈ (D.along (root r t)).space a d L 0) :
    D.quad D.matrix (halfProd J) =
      initialSquare D.x D.u ((D.along (root r t)).edges J) := by
  have e := D.half_exchange ho adj (path_root r t) J
  let A := D.along (root r t)
  change D.quad D.matrix (halfProd J) -
    (A.quad A.lift (halfProd J) + A.quad A.lift (flip (halfProd J))) = 0 at e
  rw [← map_add,half_prod_sum,map_add,A.half_quad,D.initial_half ho adj (path_root r t) hJ,
    zero_add,← A.square_quad J (D.root_binary r t)] at e
  exact sub_eq_zero.mp e

#print axioms path_square
#print axioms tier_zero
end Data
end
end Harborth.EvenStage

