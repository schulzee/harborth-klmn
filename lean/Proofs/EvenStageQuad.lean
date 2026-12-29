import EvenStageHalf

/-! Exchange for the product YzJN in card 202, Lemma 5(a). -/
namespace Harborth.EvenStage
open Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] {a d L m n : ℕ}
abbrev Func (K : Type) := K → K → K → K → K

def flip : Func K →ₗ[K] Func K where
  toFun W u s v y := W v y u s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def mono (f e g h : ℕ) : Func K := fun u s v y => u^f*s^e*v^g*y^h

namespace Data
variable (D : Data K m n)

def quad (B : Pairing K m n) : Func K →ₗ[K] K where
  toFun W := ∑ p, ∑ q, ∑ i, ∑ j,
    lagrangeWeight D.x p * lagrangeWeight D.x q * lagrangeWeight D.u i *
    lagrangeWeight D.u j * B p i q j * W (D.u i) (D.x p) (D.u j) (D.x q)
  map_add' _ _ := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma quad_mono (B : Pairing K m n) (f e g h : ℕ) :
    D.quad B (mono f e g h) = D.prodTest B f e g h := by
  simp only [quad,LinearMap.coe_mk,AddHom.coe_mk,mono,prodTest,bil,mon,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun j _ => by ring

def defect (P : Pairing K m n) : Func K →ₗ[K] K :=
  D.quad D.matrix - (D.quad (EvenStage.lift D.matrix P) +
    (D.quad (EvenStage.lift D.matrix P)).comp flip)

lemma defect_mono {P : Pairing K m n} (ho : orthogonal D.matrix)
    (adj : Adjacency D.matrix) (hp : Path P)
    {f e g h : ℕ} (h1 : f+g+3 ≤ 2*n) (h2 : e+h+3 ≤ 2*m)
    (h3 : f+h+3 ≤ n+m) (h4 : e+g+3 ≤ n+m) :
    D.defect P (mono f e g h) = 0 := by
  have sw : flip (mono (K:=K) f e g h) = mono g h f e := by
    funext u s v y
    change v^f * y^e * u^g * s^h = _
    unfold mono; ring
  simp only [defect,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    sw,quad_mono,sub_eq_zero]
  exact D.prod_exchange ho adj hp h1 h2 h3 h4

lemma defect_product {P : Pairing K m n} (ho : orthogonal D.matrix)
    (adj : Adjacency D.matrix) (hp : Path P)
    {f e g h : ℕ} (h1 : f+g+4 ≤ 2*n) (h2 : e+h+4 ≤ 2*m)
    (h3 : f+h+5 ≤ n+m) (h4 : e+g+5 ≤ n+m) :
    D.defect P (fun u s v y => y*(u+v)*mono f e g h u s v y) = 0 := by
  have sw : (fun u s v y : K => y*(u+v)*mono f e g h u s v y) =
      mono (f+1) e g (h+1) + mono f e (g+1) (h+1) := by
    funext u s v y; simp only [Pi.add_apply,mono,pow_succ]; ring
  rw [sw,map_add,D.defect_mono ho adj hp (by omega) (by omega) (by omega) (by omega),
    D.defect_mono ho adj hp (by omega) (by omega) (by omega) (by omega),add_zero]

theorem half_exchange (D : Data K (2*a) (2*d)) {P : Pairing K (2*a) (2*d)}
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

#print axioms half_exchange
end Data
end
end Harborth.EvenStage

