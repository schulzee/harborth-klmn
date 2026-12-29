import ThreeOdd47FirstSymm
import Mathlib.Combinatorics.Nullstellensatz

/-! Step 1. Separate the columns, differentiate in a single node, and
interpolate on the product of the two lists. -/
namespace Harborth.ThreeOdd47.Slot.First
open MvPolynomial Finset Transfer
open Harborth.Even47 (weight velocity)
open Harborth.Even47.Ordered (weight_nonzero)
noncomputable section
variable {a b j : ℕ} {G : B1 a b 1} {S : System a b}
variable {f : Poly a b} {H : Lift G S ∨ Central G S}

theorem prod_deriv {k : Type} [Field k] [CharP k 2] (D : Even47.Velocity k) (x u : k) :
    D (x * u^2) = u^2 * D x := by
  rw [D.leibniz,EvenScalar.d_sq,smul_zero,zero_add,smul_eq_mul]

theorem separate_x (u : O a → K a b) (h : ∑ p, x p * (u p)^2 = 0) (i : O a) : u i = 0 := by
  let v : T a b ⊕ T a b → K a b := fun t => if t = .inl (.inl i) then 1 else 0
  obtain ⟨D,d⟩ := velocity v
  have e (p : O a) : D (x p) = if p=i then 1 else 0 := by
    have r := d (.inl (.inl p))
    simp only [v,Sum.inl.injEq] at r
    exact r
  have r := congrArg D h
  simp only [map_sum,prod_deriv,e,mul_zero,mul_ite,
    mul_one,sum_ite_eq',mem_univ,if_true,map_zero] at r
  exact sq_eq_zero_iff.mp r

theorem diagonal_samples (h : ∀ i, fold diagK (X 0 * mono 0 i 0 0 * f^2) = 0)
    (p : O a) (q : O b) : atPair (p,q) (p,q) f = 0 := by
  let u (q : O b) (p : O a) := wt (p,q) * atPair (p,q) (p,q) f
  have d := powers (yin (a:=a) (h:=b)) (fun q => ∑ p, x p * (u q p)^2)
    (by
      intro i _
      rw [← h i,fold_apply,Fintype.sum_prod_type]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_eq_single (p,q)]
      · have l : atPair (p,q) (p,q) (X 0) = x p := by simp [atPair]
        simp only [sq,at_mul,at_mono,l,diagK,if_true,u,pow_zero,one_mul,mul_one]
        ring
      · intro r _ ne
        simp [diagK,Ne.symm ne]
      · simp)
  exact (mul_eq_zero.mp (separate_x _ (d q) p)).resolve_left
    (mul_ne_zero (weight_nonzero xin _) (weight_nonzero yin _))

theorem interpolate_diag (h : f ∈ span a b (bounds a b j))
    (z : ∀ p q, atPair (p,q) (p,q) f = 0) : px 0 f = 0 := by
  classical
  have h' : px 0 f ∈ span a b (fun x y s t => x ≤ 2*a ∧ y ≤ 2*b ∧ s=0 ∧ t=0) := by
    apply span_map (px 0) h
    intro x y s t m
    rw [px,onMono_apply]; apply mono_mem; unfold bounds at m; omega
  let D : Fin 4 → Finset (K a b) := ![univ.image x,univ.image y,{0},{0}]
  apply eq_zero_of_eval_zero_at_prod_finset _ D
  · have bound : ∀ i : Fin 4, degreeOf i (px 0 f) ≤ ![2*a,2*b,0,0] i := by
      intro i
      apply degreeOf_le_iff.mpr
      intro m hm
      obtain ⟨u,v,w,l⟩ := span_iff.mp h' m hm
      fin_cases i <;> simp [u,v,w,l]
    intro i
    apply lt_of_le_of_lt (bound i)
    fin_cases i <;> simp [D,card_image_of_injective _ xin,card_image_of_injective _ yin,O]
  · intro t ht
    obtain ⟨p,_,hp⟩ := mem_image.mp (show t 0 ∈ univ.image x from ht 0)
    obtain ⟨q,_,hq⟩ := mem_image.mp (show t 1 ∈ univ.image y from ht 1)
    rw [← z p q,← aeval_eq_eval]
    clear z h'
    induction h using Submodule.span_induction with
    | mem f m =>
      obtain ⟨i,k,l,r,m,rfl⟩ := m
      rw [px,onMono_apply,at_mono,m.2.2]
      simp [mono,pow_add,← hp,← hq]; ring
    | zero => simp
    | add _ _ _ _ i k => rw [map_add,map_add,map_add,i,k]
    | smul _ _ _ i => rw [map_smul,map_smul,map_smul,i]

theorem alternation (H : Lift G S ∨ Central G S) : Alternation H := by
  intro j v
  exact interpolate_diag (line H (j+1)).property (diagonal_samples v.diagonal_moment)

#print axioms alternation
end
end Harborth.ThreeOdd47.Slot.First
