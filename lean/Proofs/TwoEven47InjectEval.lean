import TwoEven47InjectPoly
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}

open Harborth.Even47

def tab : Poly a b →ₐ[K a b] Ordered.Slot a b :=
  aeval ![(fun _ p _ _ => s p),(fun q _ _ _ => u q),(fun _ _ _ r => s r),(fun _ _ t _ => u t)]

theorem tab_apply (f : Poly a b) (i : A b) (p : A a) (q : A b) (r : A a) :
    tab f i p q r = aeval ![s p,u i,s r,u q] f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [tab]
  | add f g h k => rw [map_add,map_add,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,h,k]
  | mul_X f j h =>
    rw [map_mul,map_mul,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,h]
    fin_cases j <;> simp [tab]

theorem tab_mono (x y z t : ℕ) :
    tab (mono x y z t : Poly a b) = Ordered.mono ⟨y,x,t,z⟩ := by
  funext i p q r
  rw [tab_apply]
  simp [mono,Ordered.mono]; ring

theorem tab_rev (f : Poly a b) : tab (rev f) = Ordered.rev (tab f) := by
  funext i p q r
  rw [tab_apply,Ordered.rev,tab_apply,rev,aeval_rename]
  have e : ![s p,u i,s r,u q] ∘ flip = (![s r,u q,s p,u i] : Fin 4 → K a b) := by
    funext j;fin_cases j <;> rfl
  rw [e]

theorem tab_wz : tab (wz : Poly a b) = Ordered.wz a b := by
  funext i p q r
  simp [tab_apply,wz,Ordered.wz]

def M (G : B1 a b) : Poly a b →ₗ[K a b] K a b := (Positive.M G).comp tab.toLinearMap
def Vanish (G : B1 a b) (f : Poly a b) := Ordered.Vanish G (tab f)

theorem free_target (G : B1 a b) {f : Poly a b}
    (h : f ∈ span a b (fun _ _ z t => z+1 < 2*a ∧ t+1 < 2*b)) : M G f = 0 := by
  apply LinearMap.mem_ker.mp
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨x,y,z,t,p,rfl⟩
  apply LinearMap.mem_ker.mpr
  change Positive.M G (tab _) = _
  rw [tab_mono]
  exact Positive.free G (by simp only [Path.short]; omega)

#print axioms tab_mono
#print axioms free_target
end
end Harborth.TwoEven47.Inject
