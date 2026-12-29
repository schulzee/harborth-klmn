import BalancedBox

namespace Harborth.Paper2.Balanced
open Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {n a b r s : ℕ}
  {w : Fin n → K} {f g : K → K → K}

def B (L : Tournament (Fin n)) (w : Fin n → K) (f g : K → K → K) :=
  ∑ i, ∑ j, tourEntry (K:=K) (L.adj i j) * lagWt w i * lagWt w j *
    (w i + w j) * f (w i) (w j) * g (w j) (w i)

omit [CharP K 2] in
lemma moment (hw : Function.Injective w) (hf : Box (a+1) (b+1) f)
    (hg : Box (r+1) (s+1) g) (h : b+r+3 ≤ n) (x : K) :
    ∑ j, lagWt w j * (x + w j) * f x (w j) * g (w j) x = 0 := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  simp only [hp,hq,Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ => ?_
  have h₁ : u.2.val + v.1.val + 1 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have h₂ : u.2.val + v.1.val + 1 + 1 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have e (j : Fin n) : lagWt w j * (x+w j) * (p u * x ^ u.1.val * w j ^ u.2.val) *
      (q v * w j ^ v.1.val * x ^ v.2.val) =
      (lagWt w j * w j ^ (u.2.val + v.1.val) * x +
       lagWt w j * w j ^ (u.2.val + v.1.val+1)) *
        (p u * x ^ u.1.val * q v * x ^ v.2.val) := by simp only [pow_add,pow_one]; ring
  simp_rw [e]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    lagWt_sum_pow_zero hw h₁,lagWt_sum_pow_zero hw h₂]; ring

omit [CharP K 2] in
lemma split (L : Tournament (Fin n)) (d : Fin n → Fin n → K) (hd : ∀ i, d i i = 0) :
    (∑ i, ∑ j, tourEntry (K:=K) (L.adj i j) * (d i j + d j i)) =
    ∑ i, ∑ j, d i j := by
  simp only [mul_add,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => tourEntry (K:=K) (L.adj i j) * d j i)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · simp [e,hd]
  rw [← add_mul,tourEntry_add_complete L e,one_mul]

lemma symm (L : Tournament (Fin n)) (hw : Function.Injective w)
    (hf : Box (a+1) (b+1) f) (hg : Box (a+1) (b+1) g) (h : a+b+3 ≤ n) :
    B L w f g = B L w g f := by
  let d (i j : Fin n) := lagWt w i * lagWt w j * (w i+w j) *
      f (w i) (w j) * g (w j) (w i)
  have z : (∑ i, ∑ j, d i j) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have p := congrArg (lagWt w i * ·) (moment hw hf hg (by omega) (w i))
    simpa only [d,Finset.mul_sum, mul_assoc,mul_zero] using p
  apply sub_eq_zero.mp
  rw [char2_sub_eq_add,← z,← split L d (fun i => by simp [d,char2_add_self])]
  unfold B
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold d; ring

lemma orthogonal (L : Tournament (Fin n)) (hw : Function.Injective w)
    (hf : Box (a+1) (a+1) f) (hg : Box (a+1) (a+1) g) (h : a+a+3 ≤ n)
    (sf : ∀ x y, f x y = f y x) (sg : ∀ x y, g x y = g y x) :
    B L w (fun x y => (x+y)*f x y) g = 0 := by
  let d (i j : Fin n) := w i * lagWt w i * lagWt w j * (w i+w j) *
      f (w i) (w j) * g (w j) (w i)
  have z : (∑ i, ∑ j, d i j) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have p := congrArg (w i * lagWt w i * ·) (moment hw hf hg h (w i))
    simpa only [d,Finset.mul_sum,mul_assoc,mul_zero] using p
  rw [← z,← split L d (fun i => by simp [d,char2_add_self])]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only [d]
  rw [sf (w j) (w i),sg (w i) (w j)]
  ring

#print axioms symm
#print axioms orthogonal
end
end Harborth.Paper2.Balanced
