import TwoEven47GridWeights
import TwoEven47GridMask
namespace Harborth.TwoEven47.Special
open Even47 Finset Matrix Module LinearMap Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift
open Harborth.ThreeOdd47.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

abbrev Vec (a d j : ℕ) := Box a d j → Ext a d
abbrev Small (a d j : ℕ) := Box a d j → K a d

def value (f : Vec a d j) (p : A a) (q : A d) (t : T a d) :=
  ∑ i, f i * emb a d (s p) ^ i.1.val * emb a d (u q) ^ i.2.1.val * labA t ^ i.2.2.val

def Normal (f : Vec a d j) (v : Small a d j) :=
  ∀ i, Red (eps (K a d) ^ min i.2.2.val a * f i) (v i)

variable {f : Vec a d j} {v : Small a d j}

theorem representative (D : B1 a d) (hv : v ∈ limA D j) :
    ∃ f ∈ specA D j, Normal f v := by
  obtain ⟨g,⟨f,hf,eq⟩,c⟩ := hv
  refine ⟨f,hf,?_⟩
  intro i
  have e : eps (K a d) ^ min i.2.2.val a * f i = inc (g i) := congrFun eq i
  rw [e,← c i]
  simpa [Polynomial.coeff_zero_eq_eval_zero] using Red.poly (g i)

def lead (v : Small a d j) : Slot a d :=
  ∑ i, if i.2.2.val ≤ a then v i • mono ⟨i.2.1.val,i.1.val,0,i.2.2.val⟩ else 0

def wide (v : Small a d j) : Slot a d :=
  ∑ i, if a ≤ i.2.2.val then v i • mono ⟨i.2.1.val,i.1.val,a+d-1-i.2.2.val,0⟩ else 0

theorem vanish (hf : f ∈ ker (eqA labA j).mulVecLin) (p : A a) (q : A d) :
    value f p q (.inl p) = 0 := by
  let U := (eqA labA j).mulVecLin f
  have hU : U = 0 := hf
  have e : value f p q (.inl p) =
      ∑ r : Fin (d-j), emb a d (u q) ^ r.val * U (p,r) := by
    simp only [U,mulVecLin_apply,mulVec,dotProduct,eqA,of_apply,
      mul_sum,ite_mul,mul_ite,zero_mul,mul_zero]
    rw [sum_comm]
    unfold value
    apply sum_congr rfl
    intro i _
    rw [sum_ite_eq' _ i.2.1]
    simp only [mem_univ,if_true]
    ring
  simp [e,hU]

#print axioms representative
#print axioms vanish
end
end Harborth.TwoEven47.Special
