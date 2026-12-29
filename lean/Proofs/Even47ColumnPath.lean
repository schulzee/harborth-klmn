import Even47DiagonalPath
import Even47Complement
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J : Slot a d}

def Vanish (D : B1 a d) (J : Slot a d) : Prop :=
  ∀ i p q r, p ≠ r → i ≠ q → D.R (.inl (p,i)) (.inl (r,q)) = 1 → J i p q r = 0

def costAt (J : Slot a d) (i : A d) :=
  ∑ p, ∑ r ∈ univ.erase p, weight (s (d:=d)) p * weight s r * s p * J i p i r ^ 2

theorem column_swap (D : B1 a d) (i : A d) (f : A a → A a → K a d) :
    (∑ b, ∑ t ∈ univ.erase b, weight (s (d:=d)) b * weight s t * entry D b i t i *
      (f b t + f t b)) = ∑ b, ∑ t ∈ univ.erase b, weight (s (d:=d)) b * weight s t * f b t := by
  simp only [mul_add,sum_add_distrib]
  rw [Compare.off_swap (fun b t => weight (s (d:=d)) b * weight (s (d:=d)) t * Path.entry D b i t i * f t b),
    ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have ne := (mem_erase.mp ht).1.symm
  have h : Path.entry D b i t i (k:=K a d) + Path.entry D t i b i = 1 := by
    rw [Path.entry,Path.entry,← map_add,Path.transpose_entry]
    simp [ne]
  rw [← add_mul,mul_comm (weight (s (d:=d)) t) (weight (s (d:=d)) b), ← mul_add,h,mul_one]

theorem column_path (h : Vanish D J) (sym : rev J = J) :
    R D (wu a d * J * J) = ∑ i, weight u i ^ 2 * u i * costAt J i := by
  have col (i : A d) : costAt J i =
      ∑ p, ∑ r ∈ univ.erase p, weight (s (d:=d)) p * weight s r * entry D p i r i *
        (s p * J i p i r ^ 2 + s r * J i r i p ^ 2) := by
    rw [column_swap D i (fun p r => s p * J i p i r ^ 2)]
    simp only [costAt,mul_assoc]
  change slotSum D _ = _
  unfold slotSum
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [col,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [← sum_erase_add _ _ (mem_univ p),mul_sum]
  simp only [Pi.mul_apply,wu,CharTwo.add_self_eq_zero,zero_mul,mul_zero,sum_const_zero,add_zero]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_eq_single i]
  · have e : J i r i p = J i p i r := congrFun (congrFun (congrFun (congrFun sym i) p) i) r
    rw [e]; ring
  · intro q _ hq
    have bits : ∀ z : F, z = 0 ∨ z = 1 := by decide
    rcases bits (D.R (.inl (p,i)) (.inl (r,q))) with e|e
    · simp [entry,e]
    · rw [h i p q r (mem_erase.mp hr).1.symm (Ne.symm hq) e]; ring
  · simp

#print axioms column_path
end
end Harborth.Even47.Ordered
