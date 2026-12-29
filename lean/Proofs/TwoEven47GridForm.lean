import TwoEven47GridCenter
namespace Harborth.TwoEven47.Grid
open Even47 Even47.Ordered Even47.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

def form (D : B1 a d) : Slot a d →ₗ[K a d] Slot a d →ₗ[K a d] K a d :=
  LinearMap.mk₂ _ (fun J L => target D (wz a d * J * flipMap a d L))
    (by intros; rw [mul_add,add_mul,map_add])
    (by intros; rw [mul_smul_comm,smul_mul_assoc,map_smul])
    (by intros; rw [map_add,mul_add,map_add])
    (by intros; rw [map_smul,mul_smul_comm,map_smul])

def perp (B : Slot a d →ₗ[K a d] Slot a d →ₗ[K a d] K a d) (S : Space a d) :
    Space a d where
  carrier := {J | ∀ L ∈ S, B J L = 0}
  add_mem' := by intro J L h g v hv; rw [map_add,LinearMap.add_apply,h _ hv,g _ hv,add_zero]
  zero_mem' := by intro v hv; rw [map_zero,LinearMap.zero_apply]
  smul_mem' := by intro c J h v hv; rw [map_smul,LinearMap.smul_apply,h _ hv,smul_zero]

def middleB (D : B1 a d) :=
  BSpace a d ⊓ perp (form D).flip (coreSpace a d ⊔ BSpace a d)
def middleA (D : B1 a d) :=
  ASpace a d ⊓ perp (form D) (coreSpace a d ⊔ ASpace a d ⊔ middleB D)

def center (D : B1 a d) := coreSpace a d ⊔ middleA D ⊔ middleB D

theorem center_support (D : B1 a d) : center D ≤ spanOf (support a d) :=
  sup_le (sup_le (core_support _ _) (inf_le_left.trans (A_support _ _)))
    (inf_le_left.trans (B_support _ _))

#print axioms center_support
end
end Harborth.TwoEven47.Grid
