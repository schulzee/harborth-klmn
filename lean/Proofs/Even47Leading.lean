import Even47Field
namespace Harborth.Even47.Limits
open Harborth.EvenStage.OrderOne.Shift Polynomial Finset
noncomputable section
variable {k I : Type} [Field k]

/-- Specialization of a rational function at zero, with an explicit regular representative. -/
def Red (f : Fr k) (x : k) : Prop :=
  ∃ p q : k[X], q.eval 0 ≠ 0 ∧ inc p = f * inc q ∧ p.eval 0 = x * q.eval 0

namespace Red
variable {f g : Fr k} {x y : k}

theorem poly (p : k[X]) : Red (inc p) (p.eval 0) :=
  ⟨p,1,by simp,by simp,by simp⟩

theorem const (x : k) : Red (algebraMap k (Fr k) x) x := by
  change Red (inc (C x)) x
  simpa using poly (C x)

theorem zero : Red (0 : Fr k) 0 := by simpa using const (0 : k)
theorem one : Red (1 : Fr k) 1 := by simpa using const (1 : k)

theorem eq_zero (h : Red f x) (e : f = 0) : x = 0 := by
  obtain ⟨p,q,hq,hp,he⟩ := h
  rw [e,zero_mul] at hp
  have hz : p = 0 := inc_inj (hp.trans (map_zero _).symm)
  rw [hz,eval_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right hq

theorem ne_zero (h : Red f x) (hx : x ≠ 0) : f ≠ 0 := fun e => hx (h.eq_zero e)

theorem mul (h : Red f x) (l : Red g y) : Red (f*g) (x*y) := by
  obtain ⟨p,q,hq,hp,he⟩ := h
  obtain ⟨u,v,hv,hu,hw⟩ := l
  exact ⟨p*u,q*v,by rw [eval_mul]; exact mul_ne_zero hq hv,
    by rw [map_mul,map_mul,hp,hu]; ring, by rw [eval_mul,eval_mul,he,hw]; ring⟩

theorem add (h : Red f x) (l : Red g y) : Red (f+g) (x+y) := by
  obtain ⟨p,q,hq,hp,he⟩ := h
  obtain ⟨u,v,hv,hu,hw⟩ := l
  exact ⟨p*v+u*q,q*v,by rw [eval_mul]; exact mul_ne_zero hq hv,
    by simp only [map_add,map_mul,hp,hu]; ring, by simp only [eval_add,eval_mul,he,hw]; ring⟩

theorem inv (h : Red f x) (hx : x ≠ 0) : Red f⁻¹ x⁻¹ := by
  have hf := h.ne_zero hx
  obtain ⟨p,q,hq,hp,he⟩ := h
  exact ⟨q,p,by rw [he]; exact mul_ne_zero hx hq,
    by rw [hp, inv_mul_cancel_left₀ hf],by rw [he,inv_mul_cancel_left₀ hx]⟩

theorem pow (h : Red f x) (n : ℕ) : Red (f^n) (x^n) := by
  induction n with
  | zero => simpa using (one (k:=k))
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem sum {s : Finset I} {f : I → Fr k} {x : I → k} (h : ∀ i ∈ s, Red (f i) (x i)) :
    Red (∑ i ∈ s, f i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (k:=k))
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem prod {s : Finset I} {f : I → Fr k} {x : I → k} (h : ∀ i ∈ s, Red (f i) (x i)) :
    Red (∏ i ∈ s, f i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (k:=k))
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))
end Red

theorem erase_cond [DecidableEq I] [Fintype I] (f : I → k) (i : I) :
    ∏ j ∈ univ.erase i, f j = ∏ j, if j = i then 1 else f j := by
  rw [← prod_erase univ (f:=fun j => if j = i then 1 else f j) (a:=i) (by simp)]
  exact prod_congr rfl fun j hj => (if_neg (mem_erase.mp hj).1).symm

variable {a d : ℕ}
def eps (k : Type) [Field k] := inc (X : k[X])
def adjusted (t : T a d) : Fr (K a d) :=
  algebraMap (K a d) (Fr (K a d)) (node (.inl t)) +
  eps (K a d) * algebraMap (K a d) (Fr (K a d)) (lam t)
def uProd (a d : ℕ) : K a d := ∏ i : A d, u i

theorem eps_ne : eps k ≠ 0 := (map_ne_zero_iff _ inc_inj).mpr X_ne_zero

theorem eps_red : Red (eps k) 0 := by simpa [eps] using Red.poly (X : k[X])

theorem adjusted_red (t : T a d) : Red (adjusted t) (node (.inl t)) := by
  simpa [adjusted] using (Red.const (node (a:=a) (d:=d) (.inl t))).add
    (eps_red.mul (Red.const (lam t)))

theorem u_ne (i : A d) : u (a:=a) i ≠ 0 := (independent_nodes a d).ne_zero _

theorem uProd_ne : uProd a d ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => u_ne _

theorem transformA (p : A a) : extend a d (lam (.inl p)) =
    eps (K a d) * adjusted (a:=a) (d:=d) (.inl p) := extend_node _

theorem transformB (i : A d) : extend a d (lam (.inr i)) =
    (adjusted (a:=a) (d:=d) (.inr i))⁻¹ := extend_node _

theorem redA (p : A a) : Red (extend a d (lam (.inl p))) 0 := by
  rw [transformA]
  simpa using eps_red.mul (adjusted_red (a:=a) (d:=d) (.inl p))

theorem redB (i : A d) : Red (extend a d (lam (.inr i))) (u i)⁻¹ := by
  rw [transformB]
  exact (adjusted_red _).inv (u_ne _)

theorem splitA (p : A a) :
    extend a d (weight lam (.inl p)) =
      (∏ r ∈ univ.erase p, (extend a d (lam (.inl p)) + extend a d (lam (.inl r)))⁻¹) *
      ∏ i : A d, (extend a d (lam (.inl p)) + extend a d (lam (.inr i)))⁻¹ := by
  simp only [weight,_root_.map_prod,apply_ite,erase_cond]
  rw [Fintype.prod_sum_type]
  simp

theorem splitB (i : A d) :
    extend a d (weight lam (.inr i)) =
      (∏ p : A a, (extend a d (lam (.inr i)) + extend a d (lam (.inl p)))⁻¹) *
      ∏ q ∈ univ.erase i, (extend a d (lam (.inr i)) + extend a d (lam (.inr q)))⁻¹ := by
  simp only [weight,_root_.map_prod,apply_ite,erase_cond]
  rw [Fintype.prod_sum_type]
  simp

theorem leadingA (p : A a) :
    Red (eps (K a d) ^ (2*a-1) * extend a d (weight lam (.inl p)))
      (weight s p * uProd a d) := by
  rw [splitA,← mul_assoc,show eps (K a d) ^ (2*a-1) =
    ∏ _ ∈ univ.erase p, eps (K a d) by simp [A],← prod_mul_distrib]
  apply Red.mul
  · apply Red.prod
    intro r hr
    rw [transformA,transformA,← mul_add,mul_inv,← mul_assoc,mul_inv_cancel₀ eps_ne,one_mul]
    apply ((adjusted_red _).add (adjusted_red _)).inv
    rw [Ne,CharTwo.add_eq_zero]
    exact fun e => (mem_erase.mp hr).1 (Sum.inl.inj (Sum.inl.inj (node_injective e.symm)))
  · apply Red.prod
    intro i _
    simpa using ((redA (d:=d) p).add (redB (a:=a) i)).inv (by simpa using u_ne (a:=a) i)

#print axioms leadingA

theorem reciprocal_weight (i : A d) :
    (∏ _ : A a, ((u (a:=a) i)⁻¹ + 0)⁻¹) *
    (∏ q ∈ univ.erase i, ((u (a:=a) i)⁻¹ + (u q)⁻¹)⁻¹) =
    weight u i * (u i)^(2*(a+d)-2) * uProd a d := by
  have h (q : A d) : ((u (a:=a) i)⁻¹ + (u q)⁻¹)⁻¹ =
      (u i + u q)⁻¹ * u i * u q := by
    rw [show (u (a:=a) i)⁻¹ + (u q)⁻¹ = (u i + u q) / (u i * u q) by
      field_simp [u_ne]; ring, inv_div, div_eq_mul_inv]; ring
  have hd : 0 < d := by have := i.isLt; omega
  simp only [add_zero,inv_inv,h,prod_mul_distrib,prod_const,card_univ,card_erase_of_mem,
    mem_univ, A,Fintype.card_fin,weight]
  unfold uProd
  rw [← prod_erase_mul univ (u (a:=a)) (mem_univ i)]
  have e : u (a:=a) i ^ (2*a) * u i ^ (2*d-1) = u i ^ (2*(a+d)-2) * u i := by
    rw [← pow_add,show 2*a+(2*d-1) = (2*(a+d)-2)+1 by omega,pow_succ]
  rw [← mul_assoc,mul_left_comm, e]; ring

theorem leadingB (i : A d) :
    Red (extend a d (weight lam (.inr i))) (weight u i * (u i)^(2*(a+d)-2) * uProd a d) := by
  rw [splitB,← reciprocal_weight]
  apply Red.mul
  · apply Red.prod
    intro p _
    exact ((redB i).add (redA p)).inv (by simp [u_ne])
  · apply Red.prod
    intro q hq
    apply ((redB _).add (redB _)).inv
    rw [Ne,CharTwo.add_eq_zero,inv_inj]
    exact fun e => (mem_erase.mp hq).1 (Sum.inr.inj (Sum.inl.inj (node_injective e.symm)))

#print axioms leadingB
end
end Harborth.Even47.Limits
