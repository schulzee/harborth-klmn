import EvenTranslateSlice
import EvenTranslateClear
namespace Harborth.EvenStage.OrderOne.Shift
open Polynomial
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}

def Lifted (A : Array4 K[X] m n) (x y z w : K) := val A (C x) (C y) (C z) (C w)

lemma extract_val (A : Array4 K[X] m n) (N : ℕ) (x y z w : K) :
    val (extract A N) x y z w = (Lifted A x y z w).coeff N := by
  simp only [Lifted,val,extract,finsetSum_coeff,←map_pow]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [coeff_mul_C,coeff_mul_C,coeff_mul_C,coeff_mul_C]

def Source (A : Array4 K m n) (f g : I m) (k l : I n) :=
  SliceHit K f.val (fun i => ∃ p q : I m, p.val = i ∧ g.val ≤ q.val ∧ A p q k l ≠ 0)

theorem translate [CharP K 2] (A : Array4 K m n) (ne : A ≠ 0) (ha : Alt4 A)
    (φ : K →+* Fr K) :
    ∃ (B : Array4 K m n) (N : ℕ) (r : Fr K) (F : K → K → K → K → K[X]),
      B ≠ 0 ∧ Alt4 B ∧ (∀ i j k l, B i j k l ≠ 0 → Source A i j k l) ∧
      (∀ x y z w, val B x y z w = (F x y z w).coeff N) ∧
      (∀ x y z w, φ x = base x + inc X → φ y = base y + inc X →
        φ z = base z → φ w = base w → inc (F x y z w) = r * φ (val A x y z w)) := by
  obtain ⟨C₀,r,hc,hs,h⟩ := clear_coeffs φ A ne ha
  obtain ⟨N,nz,bd⟩ := max_coeff (action_ne hc)
  refine ⟨extract (action C₀) N,N,r,Lifted (action C₀),nz,extract_alt (action_alt hs) N,
    ?_,extract_val _ _,?_⟩
  · intro i j k l e
    obtain ⟨m',n',c,d,src,deg,t⟩ := hit bd e
    refine ⟨m',n',c,d,?_,deg,t⟩
    intro f hf
    obtain ⟨p,q,eq,le,u⟩ := src f hf
    exact ⟨p,q,eq,le,(h p q k l).2 u⟩
  · intro x y z w hx hy hz hw
    unfold Lifted
    rw [action_eval]
    simp only [val,map_sum,map_mul,map_pow,map_add,Finset.mul_sum,hx,hy,hz,hw]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [(h i j k l).1]
    simp only [base,RingHom.coe_comp,Function.comp_apply,mul_assoc]

theorem cap_one {a d : ℕ} {A : Array4 K d a}
    (h : ∀ i j k l, A i j k l ≠ 0 → orig a d 1 ((i.val:ℤ)-d+1) ((k.val:ℤ)-a+1)
      ((j.val:ℤ)-d+1) ((l.val:ℤ)-a+1))
    {i j : I d} {k l : I a} (src : Source A i j k l) : RowHit K d a 1 k i l j := by
  obtain ⟨m',n',c,e,hh,deg,t⟩ := src
  refine ⟨m',n',c,e,?_,deg,t⟩
  intro f hf
  obtain ⟨p,q,eq,le,u⟩ := hh f hf
  refine ⟨q.val,le,?_⟩
  rw [← eq]
  have H := h p q k l u
  unfold orig caps at *
  omega

theorem cap_two {a d : ℕ} {B : Array4 K d a}
    (h : ∀ i j k l, B i j k l ≠ 0 → RowHit K d a 1 k i l j)
    {i j : I d} {k l : I a} (src : Source (switch B) k l i j) : ColumnHit K d a 1 k i l j := by
  obtain ⟨m',n',c,e,hh,deg,t⟩ := src
  refine ⟨m',n',c,e,?_,deg,t⟩
  intro f hf
  obtain ⟨p,q,eq,le,u⟩ := hh f hf
  rw [← eq]
  exact ⟨q.val,le,h i j p q u⟩

#print axioms translate
end
end Harborth.EvenStage.OrderOne.Shift
