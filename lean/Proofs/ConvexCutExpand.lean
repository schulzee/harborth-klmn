import ConvexCutDefs

/-! Expand the weighted grid test into pairings of monomial chains. -/
namespace Harborth.BasePaper.Spoke.Convex
open Harborth.Paper1 Harborth.EvenStage Finset
noncomputable section
variable {K : Type} [Field K] {a d c n : ℕ}

variable (u : Fin (2*a+1) → K) (t : Fin (2*d) → K)
    (R : Pairing K (2*a+1) (2*d)) (J : Extract.Box K c n)

def tensor (A B : EdgeVec K (2*a+1) (2*d)) : Pairing K (2*a+1) (2*d) := fun i x j y => A i x * B j y
def contract : Pairing K (2*a+1) (2*d) →ₗ[K] K where
  toFun Z := ∑ i, ∑ x, ∑ j, ∑ y, R i x j y * Z i x j y
  map_add' := by intros; simp [mul_add,sum_add_distrib]
  map_smul' := by
    intros
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def tab (p q e f : ℕ) : Pairing K (2*a+1) (2*d) := fun i x j y =>
  mon u t e p i x * mon u t f q j y * ((t x + t y) * Extract.val J (t x) (u i) (t y) (u j))

lemma tab_sum (p q e f : ℕ) :
    tab u t J p q e f = ∑ x, ∑ y, ∑ i, ∑ j, J x y i j •
      (tensor (mon u t (e+x.val+1) (p+i.val)) (mon u t (f+y.val) (q+j.val)) +
       tensor (mon u t (e+x.val) (p+i.val)) (mon u t (f+y.val+1) (q+j.val))) := by
  funext r a s b
  simp only [tab,Extract.val,mul_sum,Finset.sum_apply,Pi.smul_apply,Pi.add_apply,tensor,mon,pow_add,smul_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma pair_tensor (A B : EdgeVec K (2*a+1) (2*d)) :
    contract R (tensor A B) = bil R A B := by
  simp only [contract,tensor,LinearMap.coe_mk,AddHom.coe_mk,bil,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma contract_zero (hu : Function.Injective u) (ht : Function.Injective t)
    (adj : Adjacency R) (kill : ∀ A B, cyclic B → bil R A B = 0) (caps : Caps a d J)
    (p q r s : ℕ) (hpq : p+q ≤ 2*a) (hrs : r+s+2 ≤ 2*d)
    (hrq : r+q ≤ a+d) (hsp : s+p ≤ a+d) :
    contract R (tab u t J p q r s) = 0 := by
  have mono (f e g h : ℕ) (h1 : f+g+3 ≤ 2*(2*d)) (h2 : e+h+3 ≤ 2*(2*a+1))
      (h3 : f+h+3 ≤ 2*d+(2*a+1)) (h4 : e+g+3 ≤ 2*d+(2*a+1)) :
      contract R (tensor (mon u t f e) (mon u t g h)) = 0 := by
    rw [pair_tensor]
    rcases low_slot h1 h2 h3 h4 with ⟨b,l⟩|⟨b,l⟩
    · have cy := mon_cyclic hu ht b l
      rw [← flip_cycle adj _ _ cy]
      exact kill _ _ cy
    exact kill _ _ (mon_cyclic hu ht b l)
  rw [tab_sum]
  simp only [map_sum,map_smul,smul_eq_mul,map_add]
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ =>
    sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases nz : J x y i j = 0
  · rw [nz,zero_mul]
  obtain ⟨hxy,hij,hx,hy⟩ := caps x y i j nz
  rw [mono _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      mono (r+x.val) _ _ _ (by omega) (by omega) (by omega) (by omega),add_zero,mul_zero]

#print axioms contract_zero
end
end Harborth.BasePaper.Spoke.Convex
