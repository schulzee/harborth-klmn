import TwoEven47GridValue
namespace Harborth.TwoEven47.Special
open Even47 Finset Matrix Module LinearMap Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift
open Harborth.ThreeOdd47.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

def base (D : B1 a d) (t : T a d) (p : A a) (q : A d) (e g : ℕ) :=
  weight s p * weight u q * algebraMap F (K a d) (D.R (.inl (p,q)) (.inr t)) * s p ^ e * u q ^ g

def raw (D : B1 a d) (f : Vec a d j) (e g h : ℕ) :=
  ∑ p : A a, ∑ q : A d, ∑ t : T a d, emb a d (base D t p q e g) *
    (weight labA t * labA t ^ h * value f p q t)

theorem raw_eval (D : B1 a d) (f : Vec a d j)
    (e : Fin (a+j)) (g : Fin (d+j)) (h : Fin (a+d)) :
    (mat labA D j).mulVecLin f (e,g,h) = raw D f e.val g.val h.val := by
  simp only [mulVecLin_apply,mulVec,dotProduct,mat,of_apply,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro p _
  rw [sum_comm]
  apply sum_congr rfl; intro q _
  rw [sum_comm]
  apply sum_congr rfl; intro t _
  simp only [base,value,mul_sum,pow_add,weight,map_mul,map_pow,map_prod,map_inv₀,map_add,
    Function.comp_apply]
  apply sum_congr rfl;intro i _
  ring

theorem raw_rhs {D : B1 a d} {f : Vec a d j} (hf : f ∈ specA D j) :
    ∃ c : Fin (a+j) × A d → Ext a d,
      ∀ (e : Fin (a+j)) (g : Fin (d+j)) (h : Fin (a+d)),
      raw D f e.val g.val h.val =
      ∑ t : A d, emb a d (u t) ^ g.val * (emb a d (u t))⁻¹ ^ h.val * c (e,t) := by
  obtain ⟨c,k⟩ := hf.2
  refine ⟨c,?_⟩
  intro e g h
  rw [← raw_eval]
  have l := congrFun k (e,g,h)
  change _ = (mat labA D j).mulVecLin f (e,g,h) at l
  rw [← l]
  simp only [mulVecLin_apply,mulVec,dotProduct,rhsA',of_apply,Fintype.sum_prod_type,ite_mul,zero_mul]
  rw [sum_comm]
  simp [labA]

#print axioms raw_rhs
end
end Harborth.TwoEven47.Special
