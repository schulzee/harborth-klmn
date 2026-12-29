import SevenTraceDefs

/-! Odd row size exchange and half key. The original support suffices:
the key with the opposite orientation is equivalent by path exchange. -/
namespace Harborth.EvenStage.Data
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] {a d L : ℕ}

theorem odd_key_on_support (D : Data K (2*a+1) (2*d)) {P : Pairing K (2*a+1) (2*d)}
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) (hp : Path P)
    {J : Coeff K a d L} (hJ : J ∈ (D.along P).space a d L 1)
    (r t k l : ℕ) (hs : caps L ((r:ℤ)-d+1) ((k:ℤ)-a+1) ((t:ℤ)-d+1) ((l:ℤ)-a+1)) :
    (D.along P).key J r t k l = 0 := by
  have h : (D.along P).Keys 1 J := hJ.2
  rcases half hs (by omega) with ⟨c,hc,cl,u,v,w,z⟩|⟨c,hc,cl,u,v,w,z⟩
  · exact h c.toNat (by omega) r t k l (by omega) (by omega) (by omega) (by omega)
  · rw [← key_exchange 1 D ho adj hp (J:=J) (c:=c.toNat) hJ.1
        (r:=t) (t:=r) (k:=l) (l:=k) (by omega) (by omega) (by omega) (by omega)]
    exact h c.toNat (by omega) t r l k (by omega) (by omega) (by omega) (by omega)

theorem odd_initial_half (D : Data K (2*a+1) (2*d)) {P : Pairing K (2*a+1) (2*d)}
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) (hp : Path P)
    {J : Coeff K a d L} (hJ : J ∈ (D.along P).space a d L 1) :
    (D.along P).halfTest J = 0 := by
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [odd_key_on_support D ho adj hp hJ _ _ _ _ w.property.2.1, mul_zero]

theorem odd_half_exchange (D : Data K (2*a+1) (2*d)) {P : Pairing K (2*a+1) (2*d)}
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) (hp : Path P)
    (J : Coeff K a d L) :
    D.defect P (fun u s v y => y*(u+v)*eval J u s v y*halfEval J u s v y) = 0 := by
  let W (r t : Atom a d L) : Func K := fun u s v y =>
    y*(u+v)*alt r u s v y*(term t.val.1 u s * term t.val.2 v y)
  have form : (fun u s v y => y*(u+v)*eval J u s v y*halfEval J u s v y) =
      ∑ r, ∑ t, (J r*J t) • W r t := by
    funext u s v y
    simp only [eval,halfEval,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
      Finset.sum_mul,W]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => by ring
  rw [form,map_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  have hr := r.property.2.1
  have ht := t.property.2.1
  unfold caps at hr ht
  let M (p q : Slot a d L) : Func K := fun u s v y => y*(u+v)*
    mono (p.1+t.val.1.1) (p.2+t.val.1.2) (q.1+t.val.2.1) (q.2+t.val.2.2) u s v y
  have expand : W r t = M r.val.1 r.val.2 - M r.val.2 r.val.1 := by
    funext u s v y; simp only [W,M,alt,term,Pi.sub_apply,mono,pow_add]; ring
  rw [map_smul,expand,map_sub]
  unfold M
  rw [D.defect_product ho adj hp (by omega) (by omega) (by omega) (by omega),
      D.defect_product ho adj hp (by omega) (by omega) (by omega) (by omega),sub_zero,smul_zero]

variable [CharP K 2]
theorem odd_path_square (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (t : Fin (2*d))
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {J : Coeff K a d L} (hJ : J ∈ (D.along (root r t)).space a d L 1) :
    D.quad D.matrix (halfProd J) =
      initialSquare D.x D.u ((D.along (root r t)).edges J) := by
  have e := D.odd_half_exchange ho adj (path_root r t) J
  let A := D.along (root r t)
  change D.quad D.matrix (halfProd J) -
    (A.quad A.lift (halfProd J) + A.quad A.lift (flip (halfProd J))) = 0 at e
  rw [← map_add,half_prod_sum,map_add,A.half_quad,D.odd_initial_half ho adj (path_root r t) hJ,
    zero_add,← A.square_quad J (D.root_binary r t)] at e
  exact sub_eq_zero.mp e

theorem odd_first_square (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (t : Fin (2*d))
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {J : Coeff K a d L} (hJ : J ∈ (D.along (root r t)).space a d L 1) :
    rawS D.x D.u (D.common J) =
      initialSquare D.x D.u ((D.along (root r t)).edges J) := by
  rw [← D.row_square adj (J:=J) hJ.1,D.odd_path_square r t ho adj hJ]


#print axioms odd_first_square
end
end Harborth.EvenStage.Data
