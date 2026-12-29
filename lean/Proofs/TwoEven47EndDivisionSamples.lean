import TwoEven47DivisionDefs
import Mathlib.Combinatorics.Nullstellensatz

/-! R95, Proposition 8.3. Column moments and diagonal samples. -/
namespace Harborth.TwoEven47.Inject.Division
open MvPolynomial Finset
open Harborth.Even47 (B1 K A s u weight velocity)
open Harborth.Even47.Ordered (weight_nonzero s_injective u_injective)
noncomputable section
variable {a b i j : ℕ} {G : B1 a b} {T : Tail a b} {J f g : Poly a b}
set_option maxHeartbeats 750000

def diagRead (f : Poly a b) : K a b :=
  ∑ i, weight u i ^ 2 * ∑ p, weight s p ^ 2 * tab f i p i p

theorem prod_deriv {k : Type} [Field k] [CharP k 2] (D : Even47.Velocity k) (x u : k) :
    D (x * u^2) = u^2 * D x := by
  rw [D.leibniz,EvenScalar.d_sq,smul_zero,zero_add,smul_eq_mul]

theorem separate_x (u : A a → K a b) (h : ∑ p, s p * (u p)^2 = 0) (i : A a) : u i = 0 := by
  let v : Even47.T a b ⊕ Even47.T a b → K a b := fun t => if t = .inl (.inl i) then 1 else 0
  obtain ⟨D,d⟩ := velocity v
  have e (p : A a) : D (s p) = if p=i then 1 else 0 := by
    have r := d (.inl (.inl p))
    simp only [v,Sum.inl.injEq] at r
    exact r
  have r := congrArg D h
  simp only [map_sum,prod_deriv,e,mul_zero,mul_ite,
    mul_one,sum_ite_eq',mem_univ,if_true,map_zero] at r
  exact sq_eq_zero_iff.mp r


lemma powers (w : A b → K a b) (h : ∀ i < 2*b, ∑ q, u q^i * w q = 0) (q : A b) : w q = 0 :=
  congrFun (show w = 0 by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero u_injective
    intro n
    simpa only [mul_comm] using h n.val n.isLt) q

lemma diagonal_samples (h : ∀ i, diagRead (X 0 * mono 0 i 0 0 * f^2) = 0)
    (p : A a) (q : A b) : tab f q p q p = 0 := by
  let w (q : A b) (p : A a) := weight s p * tab f q p q p
  have d := powers (a:=a) (b:=b) (fun q => weight u q ^ 2 * ∑ p, s p * (w q p)^2)
    (by
      intro i _
      rw [← h i,diagRead]
      simp only [mul_sum]
      refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
      simp [w,tab_apply,mono];ring)
  have e := (mul_eq_zero.mp (d q)).resolve_left (pow_ne_zero _ (weight_nonzero u_injective q))
  exact (mul_eq_zero.mp (separate_x _ e p)).resolve_left (weight_nonzero s_injective _)

lemma col_extend (G : B1 a b) (f : Poly a b)
    (h : ∀ i < 2*b, col G (f * mono 0 i 0 0) = 0)
    (j : ℕ) : col G (f * mono 0 j 0 0) = 0 := by
  let w (q : A b) := weight u q ^ 2 *
    ∑ p, ∑ r ∈ univ.erase p, weight s p * weight s r * Even47.Path.entry G p q r q * tab f q p q r
  have v (i : ℕ) : col G (f * mono 0 i 0 0) = ∑ q, u q^i * w q := by
    simp only [col_apply,w,mul_sum]
    refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_
    simp [tab_apply,mono];ring
  have z := powers w (by intro i hi; rw [← v,h i hi])
  simp [v,z]

def small (a : ℕ) : Pred := fun x _ z _ => x+z+2 < 4*a

lemma col_sum_rev (G : B1 a b) (h : f ∈ span a b (small a)) :
    col G f + col G (rev f) = diagRead f := by
  rw [← map_add,col_apply,diagRead]
  refine sum_congr rfl fun i _ => congrArg (_ * ·) ?_
  simp only [map_add,tab_rev,Pi.add_apply,Even47.Ordered.rev]
  rw [Even47.Ordered.column_swap G i (fun p r => tab f i p i r)]
  apply CharTwo.add_eq_zero.mp
  rw [← sum_add_distrib]
  simp only [sq,sum_erase_add _ _ (mem_univ _)]
  induction h using Submodule.span_induction with
  | mem f m =>
    obtain ⟨x,y,z,t,k,rfl⟩ := m
    have hz := Even47.double_power (s_injective (a:=a) (d:=b)) (s_injective (a:=a) (d:=b))
      (b:=z) (c:=x) (by rw [Fintype.card_fin];unfold small at k; omega)
    rw [← mul_zero (u (a:=a) i ^ y * u i ^ t),← hz]
    simp only [sum_mul,mul_sum,tab_mono,Even47.Ordered.mono]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  | zero => simp
  | add _ _ _ _ e g => simp only [map_add,Pi.add_apply,mul_add,sum_add_distrib,e,g,zero_add]
  | smul c _ _ e => simp only [map_smul,Pi.smul_apply,mul_smul_comm,← smul_sum,e,smul_zero]

lemma diagRead_zero (d : diag f = 0) : diagRead f = 0 := by
  have h (i : A b) (p : A a) : tab f i p i p = 0 := by
    have e := congrArg (aeval (![s p,u i,s p,u i] : Fin 4 → K a b)) d
    rw [diag,aeval_rename,map_zero] at e
    rw [tab_apply]
    rw [show (![s p,u i,s p,u i] : Fin 4 → K a b) ∘ ![0,1,0,1] =
        ![s p,u i,s p,u i] by funext j;fin_cases j <;> rfl] at e
    exact e
  simp [diagRead,h]

theorem col_rev (G : B1 a b) {f : Poly a b}
    (h : f ∈ span a b (fun x _ s _ => x+s+2 < 4*a)) (d : diag f = 0) :
    col G (rev f) = col G f :=
  (CharTwo.add_eq_zero.mp ((col_sum_rev G h).trans (diagRead_zero d))).symm

lemma col_sum (G : B1 a b) (h : f ∈ span a b (small a)) :
    col G f + col G (rho f) = diagRead f := by
  rw [← col_sum_rev G h]
  have e : col G (rho f) = col G (rev f) := by
    have eq (p r : A a) (i : A b) :
        (![s p,u i,s r,u i] : Fin 4 → K a b) ∘ ![2,1,0,3] =
        ![s p,u i,s r,u i] ∘ flip := by funext j;fin_cases j <;> rfl
    simp only [col_apply,tab_apply,rev,rho,aeval_rename,eq]
  rw [e]

lemma col_symm (G : B1 a b) (h : f*g ∈ span a b (small a))
    (d : xi ∣ f) (z : rho f = f) : col G (f*g) = col G (f*rho g) := by
  have q := col_sum G h
  have hd : diag (f*g) = 0 := by
    obtain ⟨k,rfl⟩ := d
    simp [diag,xi,CharTwo.add_self_eq_zero]
  rw [map_mul rho,z,diagRead_zero hd,CharTwo.add_eq_zero] at q
  exact q

#print axioms col_rev
#print axioms diagonal_samples
#print axioms col_extend
end
end Harborth.TwoEven47.Inject.Division
