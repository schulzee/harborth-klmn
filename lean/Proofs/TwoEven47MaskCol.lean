import TwoEven47InjectSystem
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 Finset MvPolynomial
noncomputable section
variable {a b : ℕ} {J f : Poly a b}

def R (G : B1 a b) : Poly a b →ₗ[K a b] K a b := (Ordered.R G).comp tab.toLinearMap

def col (G : B1 a b) : Poly a b →ₗ[K a b] K a b where
  toFun f := ∑ i, weight (u (a:=a)) i ^ 2 *
    ∑ p, ∑ r ∈ univ.erase p, weight s p * weight s r * Path.entry G p i r i * tab f i p i r
  map_add' := by intros; simp [mul_add,sum_add_distrib]
  map_smul' := by
    intros
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring

theorem col_apply (G : B1 a b) (f : Poly a b) :
    col G f = ∑ i, weight (u (a:=a)) i ^ 2 *
      ∑ p, ∑ r ∈ univ.erase p, weight s p * weight s r * Path.entry G p i r i * tab f i p i r := rfl

theorem col_eta (G : B1 a b) (f : Poly a b) : col G (eta * f) = 0 := by
  simp [col_apply,tab_apply,eta,CharTwo.add_self_eq_zero]
#print axioms col_eta

theorem col_eta_dvd (G : B1 a b) (hf : eta ∣ f) : col G f = 0 := by
  obtain ⟨g,rfl⟩ := hf
  exact col_eta G g

theorem R_col (G : B1 a b) (hv : Vanish G J) (f : Poly a b) :
    R G (xi * f * J) = col G (xi * f * J) := by
  rw [col_apply]
  change Ordered.slotSum G (tab _) = _
  rw [Ordered.slotSum,sum_comm]
  apply sum_congr rfl; intro i _
  rw [mul_sum]
  apply sum_congr rfl; intro p _
  rw [← sum_erase_add _ _ (mem_univ p),mul_sum]
  have e (q : A b) : tab (xi * f * J) i p q p = 0 := by
    simp [tab_apply,xi,CharTwo.add_self_eq_zero]
  simp only [e,mul_zero,sum_const_zero,add_zero]
  apply sum_congr rfl;intro r hr
  rw [sum_eq_single i]
  · ring
  · intro q _ hq
    have bits : ∀ z : F, z = 0 ∨ z = 1 := by decide
    rcases bits (G.R (.inl (p,i)) (.inl (r,q))) with eq|eq
    · simp [Path.entry,eq]
    simp [hv i p q r (mem_erase.mp hr).1.symm (Ne.symm hq) eq]
  simp

#print axioms R_col
end
end Harborth.TwoEven47.Inject
