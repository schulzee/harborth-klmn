import Even47CubeClear
import Even47CubeMoment

namespace Harborth.Even47.Cube
open Finset Polynomial
noncomputable section
variable {a d j l α β : ℕ} {D : B1 a d} {f : Coef a d j} {g : Coef a d l}

theorem p_le (ha : 2 ≤ a) (hd : 2 ≤ d) : P a d ≤ a+d := by
  have h (n : ℕ) (hn : 2 ≤ n) : 2*n^2 ≤ 2^(n+2) := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      by_cases h : n = 2
      · subst n; decide
      rw [show n+1+2=n+2+1 by omega,pow_succ 2 (n+2)]
      have : 3 ≤ n := by omega
      nlinarith
  apply Nat.clog_le_of_le_pow
  exact (h _ (ha.trans (le_max_left a d))).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem rank_size (ha : 2 ≤ a) (hd : 2 ≤ d) :
    Fintype.card (U a d l ⊕ U a d j) <
    2 ^ (Fintype.card (T a d) - ((a+d-P a d-1)+(a+d-P a d-1))) := by
  have h : Fintype.card (U a d l ⊕ U a d j) ≤ 2*(max a d)^2 := by
    simp only [U,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,two_mul,pow_two]
    gcongr <;> omega
  have e : 2*(max a d)^2 ≤ 2^P a d := Nat.le_pow_clog (by decide) _
  apply (h.trans e).trans_lt
  apply Nat.pow_lt_pow_right (by decide)
  have := p_le ha hd
  simp only [T,A,Fintype.card_sum,Fintype.card_fin]
  omega

def index (hα : α ≤ j+l) (hβ : β ≤ j+l) (i : U a d l) : Test a d j :=
  (⟨α+i.1.val,by omega⟩,⟨β+i.2.val,by omega⟩)

def Interp (D : B1 a d) (f : Coef a d j) (G : Test a d j → (K a d)[X]) :=
  ∀ h, (G h).degree < ↑(a+d-P a d) ∧ ∀ t, eval (lam t) (G h) = mask D f h t

theorem interpolate (ha : 2 ≤ a) (hd : 2 ≤ d) (hf : f ∈ common D j) :
    ∃ G, Interp D f G := by
  have h := (interpolant_iff D f hf.1.1.2 (p_le ha hd)).mp hf.2
  choose G hG using fun i => (h i).exists
  exact ⟨G,hG⟩

def factor (D : B1 a d) (t : T a d) (r : A a) (q : A d) (α β : ℕ) : K a d :=
  weight (s (d:=d)) r * weight (u (a:=a)) q *
    algebraMap F (K a d) (D.R (.inl (r,q)) (.inr t)) * s r ^ α * u q ^ β

variable {L : Type} [Field L]
set_option maxHeartbeats 1200000

theorem contract (hα : α ≤ j+l) (hβ : β ≤ j+l)
    {G : Test a d j → (K a d)[X]} (hG : Interp D f G) (g : Coef a d l)
    (φ ψ : K a d →+* L)
    (hs : ∀ r, φ (s r) = ψ (s r)) (hu : ∀ q, φ (u q) = ψ (u q)) (t : T a d) (z : K a d) :
    ∑ i : U a d l, φ (eval (lam t) (G (index hα hβ i))) * ψ (eval z (poly g i)) =
      ∑ r, ∑ q, φ (factor D t r q α β) * φ (value f r q (lam t)) * ψ (value g r q z) := by
  simp_rw [fun i => (hG i).2 t]
  simp only [mask,factor,_root_.map_sum,_root_.map_mul,_root_.map_pow,sum_mul]
  simp_rw [sum_comm (γ := U a d l) (α := A a),sum_comm (γ := U a d l) (α := A d)]
  refine sum_congr rfl fun r _ => sum_congr rfl fun q _ => ?_
  rw [value_poly g]
  simp only [_root_.map_sum,_root_.map_mul,_root_.map_pow,mul_sum,index,pow_add,hs,hu]
  apply sum_congr rfl; intros; ring


def cp (a d : ℕ) (b : Bool) : K a d →+* Fr2 (T a d) := copy b

theorem cp_node (b c : Bool) (v : T a d) :
    cp a d b (node (.inl v)) = cp a d c (node (.inl v)) := by
  change copy b (inc1 (T a d) _) = copy c (inc1 (T a d) _)
  rw [copy_inc,copy_inc]; simp [put]

theorem cp_factor (D : B1 a d) (t : T a d) (r : A a) (q : A d) (α β : ℕ) :
    cp a d false (factor D t r q α β) = cp a d true (factor D t r q α β) := by
  have e (v : F) : cp a d false (algebraMap F (K a d) v) =
      cp a d true (algebraMap F (K a d) v) := by
    have h : v = 0 ∨ v = 1 := by revert v; decide
    rcases h with rfl|rfl <;> simp
  simp only [factor,s,u,weight,_root_.map_mul,_root_.map_prod,map_inv₀,_root_.map_add,
    _root_.map_pow,e,cp_node false true]

theorem nat_bound {p : (K a d)[X]} (h : p.degree < ↑(a+d-P a d)) :
    p.natDegree ≤ a+d-P a d-1 := by
  by_cases hp : p = 0
  · simp [hp]
  have := (natDegree_lt_iff_degree_lt hp).mpr h
  omega

def lhs (G : Test a d j → (K a d)[X]) (f : Coef a d j)
    (hα : α ≤ j+l) (hβ : β ≤ j+l) : U a d l ⊕ U a d j → (K a d)[X] :=
  Sum.elim (fun i => G (index hα hβ i)) (poly f)

def rhs (H : Test a d l → (K a d)[X]) (g : Coef a d l)
    (hα : α ≤ j+l) (hβ : β ≤ j+l) : U a d l ⊕ U a d j → (K a d)[X] :=
  Sum.elim (poly g) (fun i => H (index (show α ≤ l+j by omega) (show β ≤ l+j by omega) i))

theorem binary_cube (ha : 2 ≤ a) (hd : 2 ≤ d) (hf : f ∈ common D j) (hg : g ∈ common D l)
    {G : Test a d j → (K a d)[X]} {H : Test a d l → (K a d)[X]}
    (hG : Interp D f G) (hH : Interp D g H) (hα : α ≤ j+l) (hβ : β ≤ j+l) :
    shiftQ (lhs G f hα hβ) (rhs H g hα hβ) = 0 := by
  apply cube_field _ _ (a+d-P a d-1) _ _ (rank_size ha hd)
  · intro t
    change ∑ i, cp a d false (eval (lam t) (lhs G f hα hβ i)) *
      cp a d true (eval (lam t) (rhs H g hα hβ i)) = 0
    rw [Fintype.sum_sum_type]
    simp only [lhs,rhs,Sum.elim_inl,Sum.elim_inr]
    rw [contract hα hβ hG g _ _ (fun _ => cp_node _ _ _) (fun _ => cp_node _ _ _)]
    conv_lhs =>
      rhs
      arg 2
      ext
      rw [mul_comm]
    rw [contract (show α ≤ l+j by omega) (show β ≤ l+j by omega) hH f _ _
      (fun _ => cp_node _ _ _) (fun _ => cp_node _ _ _)]
    simp only [cp_factor,← sum_add_distrib]
    refine sum_eq_zero fun r _ => sum_eq_zero fun q _ => ?_
    rw [mul_right_comm (cp a d true (factor D t r q α β)),CharTwo.add_self_eq_zero]
  · rintro (i|i)
    · exact nat_bound (hG _).1
    · exact nat_bound (poly_degree hf i)
  · rintro (i|i)
    · exact nat_bound (poly_degree hg i)
    · exact nat_bound (hH _).1

#print axioms binary_cube
end
end Harborth.Even47.Cube
