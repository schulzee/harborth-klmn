import FourColumnPackBase

/-! Section 6, Step 1. Pack the constant coefficients after column
inversion into a cubic tensor, retaining the highest horizontal row. -/
namespace Harborth.BasePaper.Spoke.Four
open NoPole Harborth.ParallelSmallOdd Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] {a h : ℕ}

namespace Packing

def atColumns (a : ℕ) (x z : K) : NoPole.Tensor K (a+1) 3 →ₗ[K] Box K (a+1) where
  toFun V := NoPole.sample V x z
  map_add' := by intros; simp [NoPole.sample,smul_add,sum_add_distrib]
  map_smul' := by
    intro c V
    simp only [NoPole.sample,Pi.smul_apply,RingHom.id_apply,smul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => smul_comm _ _ _

def atTop (a : ℕ) (w : K) : Box K (a+1) →ₗ[K] K where
  toFun B := ∑ k, B (Fin.last (a+1)) k * w^k.val
  map_add' := by intros; simp [add_mul,sum_add_distrib]
  map_smul' := by intros; simp [mul_sum,mul_assoc]

lemma atColumns_atom (p q : I a h) (x z : K) :
    atColumns a x z (atom p q) =
      (x^expU p * z^expU q) • monoBiv (horiz p) (horiz q) := by
  change NoPole.sample (atom p q) x z = _
  unfold NoPole.sample
  rw [sum_eq_single_of_mem (vert p) (mem_univ _)]
  · rw [sum_eq_single_of_mem (vert q) (mem_univ _)]
    · simp [atom,vert]
    · intro i _ hi; simp [atom,hi]
  · intro i _ hi; simp [atom,hi]

lemma atTop_mono (p q : I a h) (w : K) :
    atTop a w (monoBiv (horiz p) (horiz q)) =
      if hor p = a+1 then w^hor q else 0 := by
  have test : Fin.last (a+1) = horiz p ↔ hor p = a+1 := by
    rw [Fin.ext_iff]
    exact eq_comm
  simp [atTop,monoBiv,test,ite_and,ite_mul]
  rfl

end Packing
open Packing

theorem pack (A : I a h → I a h → K) (ne : A ≠ 0) (sp : Supported A) :
    ∃ V : NoPole.Tensor K (a+1) 3, V ≠ 0 ∧ (∀ i j, 3 < i.val+j.val → V i j = 0) ∧
    (∀ x y z w : K, ev _ y w (NoPole.sample V x z) =
      ∑ p, ∑ q, A p q * (x^(expU p)*y^(hor p)) * (z^(expU q)*w^(hor q))) ∧
    ∀ x z w : K, (∑ k, NoPole.sample V x z (Fin.last (a+1)) k * w^k.val) =
      ∑ p, ∑ q, if hor p = a+1 then A p q * x^(expU p) * (z^(expU q)*w^(hor q)) else 0 := by
  refine ⟨table A,table_ne A ne sp,total A sp,?_,?_⟩
  · intro x y z w
    change ev _ y w (atColumns a x z (table A)) = _
    simp only [table,map_sum,map_smul,atColumns_atom,ev_apply,evalBiv_monoBiv,
      smul_eq_mul,horiz]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  · intro x z w
    change Packing.atTop a w (atColumns a x z (table A)) = _
    simp only [table,map_sum,map_smul,atColumns_atom,atTop_mono,smul_eq_mul]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by split <;> ring

#print axioms pack
end
end Harborth.BasePaper.Spoke.Four
