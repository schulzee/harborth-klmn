import Even47CubeProduct
import Even47Path

namespace Harborth.Even47.Cube
open Finset Polynomial
noncomputable section
variable {a d j l α β : ℕ} {D : B1 a d} {f : Coef a d j} {g : Coef a d l}
set_option maxHeartbeats 1200000

theorem at_nodes (ha : 2 ≤ a) (hd : 2 ≤ d) (hf : f ∈ common D j) (hg : g ∈ common D l)
    (hα : α ≤ j+l) (hβ : β ≤ j+l) (t v : T a d) :
    (∑ r, ∑ q, factor D t r q α β * value f r q (lam t) * value g r q (lam v)) +
    (∑ r, ∑ q, factor D v r q α β * value g r q (lam v) * value f r q (lam t)) = 0 := by
  obtain ⟨G,hG⟩ := interpolate ha hd hf
  obtain ⟨H,hH⟩ := interpolate ha hd hg
  have h := shift_eval (lhs G f hα hβ) (rhs H g hα hβ) (lam t) (lam v)
  rw [binary_cube ha hd hf hg hG hH,eval_zero,eval_zero,Fintype.sum_sum_type] at h
  simp only [lhs,rhs,Sum.elim_inl,Sum.elim_inr] at h
  let e := RingHom.id (K a d)
  have h1 := contract hα hβ hG g e e (fun _ => rfl) (fun _ => rfl) t (lam v)
  have h2 := contract (show α ≤ l+j by omega) (show β ≤ l+j by omega) hH f e e
    (fun _ => rfl) (fun _ => rfl) v (lam t)
  simp only [e,RingHom.id_apply] at h1 h2
  rw [← h1,← h2]
  conv_lhs =>
    rhs
    arg 2
    ext
    rw [mul_comm]
  exact h.symm

theorem vanishesA (hf : f ∈ common D j) (p : A a) (q : A d) :
    value f p q (lam (.inl p)) = 0 := by
  have h (i : Fin (d-j)) := congrFun (LinearMap.mem_ker.mp hf.1.1.1.1) (p,i)
  suffices e : value f p q (lam (.inl p)) =
      ∑ i : Fin (d-j), (zeroA a d j).mulVecLin f (p,i) * u q ^ i.val by
    rw [e]
    exact sum_eq_zero fun i _ => by rw [h i]; simp
  simp only [value,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,zeroA,Matrix.of_apply,sum_mul]
  rw [sum_comm (γ := Fin (d-j))]
  apply sum_congr rfl
  intro i _
  simp [ite_mul]; ring

theorem vanishesB (hf : f ∈ common D j) (p : A a) (q : A d) :
    value f p q (lam (.inr q)) = 0 := by
  have h (i : Fin (a-j)) := congrFun (LinearMap.mem_ker.mp hf.1.1.1.2) (q,i)
  suffices e : value f p q (lam (.inr q)) =
      ∑ i : Fin (a-j), (zeroB a d j).mulVecLin f (q,i) * s p ^ i.val by
    rw [e]
    exact sum_eq_zero fun i _ => by rw [h i]; simp
  simp only [value,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,zeroB,Matrix.of_apply,sum_mul]
  rw [sum_comm (γ := Fin (a-j))]
  apply sum_congr rfl
  intro i _
  simp [ite_mul]; ring

def weighted (f : Coef a d j) (g : Coef a d l) (α β : ℕ) (p : A a) (i : A d)
    (r : A a) (q : A d) : K a d :=
  weight (s (d:=d)) r * weight (u (a:=a)) q * s r ^ α * u q ^ β *
    value f r q (lam (.inl p)) * value g r q (lam (.inr i))

theorem is_cycle (hα : α ≤ j+l) (hβ : β ≤ j+l) (f : Coef a d j) (g : Coef a d l)
    (p : A a) (i : A d) : Path.cycle (weighted f g α β p i) := by
  constructor
  · intro r
    simp only [weighted,value,mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_eq_zero fun y _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun x _ => ?_
    let n := β+x.2.1.val+y.2.1.val
    have h : n+1 < Fintype.card (A d) := by simp [n,A]; omega
    have hu : Function.Injective (u (a:=a) (d:=d)) :=
      node_injective.comp (Sum.inl_injective.comp Sum.inr_injective)
    have e := power hu n (by omega)
    rw [if_neg (by omega)] at e
    let c : K a d := weight (s (d:=d)) r * s r ^ α *
      (f x * s r ^ x.1.val * lam (.inl p) ^ x.2.2.val) *
      (g y * s r ^ y.1.val * lam (.inr i) ^ y.2.2.val)
    rw [← mul_zero c,← e,mul_sum]
    apply sum_congr rfl; intro q _
    simp only [c,n,pow_add]; ring
  · intro q
    simp only [weighted,value,mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_eq_zero fun y _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun x _ => ?_
    let n := α+x.1.val+y.1.val
    have h : n+1 < Fintype.card (A a) := by simp [n,A]; omega
    have hs : Function.Injective (s (a:=a) (d:=d)) :=
      node_injective.comp (Sum.inl_injective.comp Sum.inl_injective)
    have e := power hs n (by omega)
    rw [if_neg (by omega)] at e
    let c : K a d := weight (u (a:=a)) q * u q ^ β *
      (f x * u q ^ x.2.1.val * lam (.inl p) ^ x.2.2.val) *
      (g y * u q ^ y.2.1.val * lam (.inr i) ^ y.2.2.val)
    rw [← mul_zero c,← e,mul_sum]
    apply sum_congr rfl; intro r _
    simp only [c,n,pow_add]; ring

theorem local_full (ha : 2 ≤ a) (hd : 2 ≤ d) (hf : f ∈ common D j) (hg : g ∈ common D l)
    (hα : α ≤ j+l) (hβ : β ≤ j+l) (p : A a) (i : A d) :
    Path.applyGrid (weighted f g α β p i) (Path.entry D p i) = 0 := by
  rw [Path.replace D p i (is_cycle hα hβ f g p i)]
  have h := at_nodes ha hd hf hg hα hβ (.inl p) (.inr i)
  rw [← sum_add_distrib] at h
  simp_rw [← sum_add_distrib] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro q _
  by_cases hr : r = p
  · subst r; simp [weighted,vanishesA hf]
  by_cases hq : q = i
  · subst q; simp [weighted,vanishesB hg]
  have h1 := D.separate (.inl (r,q)) (.inr (.inl p)) (by simp [ends,Ne.symm hr])
  have h2 := D.separate (.inl (r,q)) (.inr (.inr i)) (by simp [ends,Ne.symm hq])
  simp only [weighted,factor,Path.via,h1,h2]; ring

theorem local_product (ha : 2 ≤ a) (hd : 2 ≤ d) (hf : f ∈ common D j) (hg : g ∈ common D l)
    (hα : α ≤ j+l) (hβ : β ≤ j+l) (p : A a) (i : A d) :
    ∑ r ∈ univ.erase p, ∑ q ∈ univ.erase i,
      weight (s (d:=d)) r * weight (u (a:=a)) q *
      algebraMap F (K a d) (D.R (.inl (p,i)) (.inl (r,q))) *
      s r ^ α * u q ^ β * value f r q (lam (.inl p)) * value g r q (lam (.inr i)) = 0 := by
  refine Eq.trans ?_ (local_full ha hd hf hg hα hβ p i)
  unfold Path.applyGrid
  rw [sum_erase univ (a := p) (by simp [vanishesA hf])]
  apply sum_congr rfl; intro r _
  rw [sum_erase univ (a := i) (by simp [vanishesB hg])]
  apply sum_congr rfl; intro q _
  unfold weighted Path.entry; ring

#print axioms local_full
#print axioms local_product
#print axioms interpolate
#print axioms binary_cube
#print axioms common_cost
end
end Harborth.Even47.Cube
