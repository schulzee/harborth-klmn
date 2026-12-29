import ThreeOdd47Recover

namespace Harborth.ThreeOdd47.Mixed
open Finset Module
noncomputable section
variable {l m k j n : ℕ}
def raiseX (i : Box (l-(j+1)) (m-(j+1)) k) : Box (l-j) (m-j) k :=
  (⟨i.1.val+1,by omega⟩,⟨i.2.1.val,by omega⟩,i.2.2)
def raiseY (i : Box (l-(j+1)) (m-(j+1)) k) : Box (l-j) (m-j) k :=
  (⟨i.1.val,by omega⟩,⟨i.2.1.val+1,by omega⟩,i.2.2)
def shift (Z : Type) [Field Z] (l m k j : ℕ) : (Box (l-(j+1)) (m-(j+1)) k → Z) →ₗ[Z] (Box (l-j) (m-j) k → Z) where
  toFun f := ∑ i, (Pi.single (raiseX i) (f i) + Pi.single (raiseY i) (f i))
  map_add' := by
    intro f g
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply,Pi.single_add]
    abel
  map_smul' := by
    intro c f
    funext z
    simp [Finset.sum_apply,Pi.single_apply,mul_sum,mul_add,mul_ite]

variable {a h : ℕ} {Z : Type} [Field Z] (φ : K a h →+* Z)

theorem value_shift (f : Coef (l-(j+1)) (m-(j+1)) a h Z) (p : O a) (q : O h) (z : T a h) :
    value φ (shift Z l m (a+h+1) j f) p q z = (φ (x p) + φ (y q))*value φ f p q z := by
  simp only [value,shift,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.add_apply,
    sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [add_mul,sum_add_distrib,Pi.single_apply,ite_mul,zero_mul,sum_ite_eq',
    mem_univ,if_true,raiseX,raiseY,pow_succ]
  ring


theorem sep_nodes (p : O a) (q : O h) : φ (x p) + φ (y q) ≠ 0 := by
  rw [← map_add]
  apply (map_ne_zero_iff φ φ.injective).mpr
  rw [Ne,CharTwo.add_eq_zero]
  intro eq
  unfold x y at eq
  have e := (independent a h).injective eq
  simp at e

theorem shift_inj (φ : K a h →+* Z) (hl : l ≤ 2*a+1) (hm : m ≤ 2*h+1) :
    Function.Injective (shift Z l m (a+h+1) j) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f z
  apply values_inj φ (by omega) (by omega)
  intro p q r
  refine (mul_eq_zero.mp ?_).resolve_left (sep_nodes φ p q)
  rw [← value_shift φ (l:=l) (m:=m) (j:=j),z]
  simp [value]

variable {B : B1 a h n} {c : Fin n}
theorem support_shift {f : Coef (l-(j+1)) (m-(j+1)) a h Z}
    (z : shift Z l m (a+h+1) j f ∈ supported φ B c (l-j) (m-j)) :
    f ∈ supported φ B c (l-(j+1)) (m-(j+1)) := by
  intro p q r e g b
  have eq := z p q r e g b
  rw [value_shift] at eq
  exact (mul_eq_zero.mp eq).resolve_left (sep_nodes φ p q)

variable {f : SideA a h (j+1) → Z}
theorem shift_localA (z : shift Z (a+1) h (a+h+1) j f ∈ localA φ B j c) : f ∈ localA φ B (j+1) c := by
  refine ⟨support_shift φ z.1,recoverA φ (by omega) ?_⟩
  intro p q
  have e := vanA φ z.2 p q
  rw [value_shift] at e
  exact (mul_eq_zero.mp e).resolve_left (sep_nodes φ p q)

theorem shift_localB {g : SideB a h (j+1) → Z}
    (z : shift Z a (h+1) (a+h+1) j g ∈ localB φ B j c) : g ∈ localB φ B (j+1) c := by
  refine ⟨support_shift φ z.1,recoverB φ (by omega) ?_⟩
  intro p q
  have e := vanB φ z.2 p q
  rw [value_shift] at e
  exact (mul_eq_zero.mp e).resolve_left (sep_nodes φ p q)

#print axioms shift_inj
#print axioms shift_localA
#print axioms shift_localB
end
end Harborth.ThreeOdd47.Mixed
