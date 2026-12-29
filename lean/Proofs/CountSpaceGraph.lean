import CountSpace

/-! Card 224, Lemma 1. The intersection of two graph subspaces
projects isomorphically to the kernel of the difference. -/
namespace Harborth.EvenStage.Positive.Filtration
open Module
variable {K α : Type} [Field K]
noncomputable section
variable (X Y : (α → K) →ₗ[K] (α → K))

def graph : Submodule K (Sum α α → K) where
  carrier := {v | X (v ∘ Sum.inl) = v ∘ Sum.inr}
  zero_mem' := map_zero X
  add_mem' := by
    intro v w hv hw
    exact (X.map_add (v ∘ Sum.inl) (w ∘ Sum.inl)).trans (congrArg₂ (· + ·) hv hw)
  smul_mem' := by
    intro c v hv
    exact (X.map_smul c (v ∘ Sum.inl)).trans (congrArg (c • ·) hv)

@[simp] theorem graph_mem {v : Sum α α → K} :
    v ∈ graph X ↔ X (v ∘ Sum.inl) = v ∘ Sum.inr := Iff.rfl

theorem graph_disjoint (inj : Function.Injective (X-Y)) : Disjoint (graph X) (graph Y) := by
  rw [Submodule.disjoint_def]
  intro v hx hy
  have h : v ∘ Sum.inl = 0 := by
    apply inj
    rw [map_zero,LinearMap.sub_apply,sub_eq_zero]
    exact (graph_mem X |>.mp hx).trans (graph_mem Y |>.mp hy).symm
  have k : v ∘ Sum.inr = 0 := by rw [← (graph_mem X).mp hx,h,map_zero]
  funext i
  cases i with
  | inl i => exact congrFun h i
  | inr i => exact congrFun k i

def graph_inter_equiv :
    ↥(graph X ⊓ graph Y) ≃ₗ[K] LinearMap.ker (X-Y) where
  toFun v := ⟨v.val ∘ Sum.inl,by
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    exact ((graph_mem X).mp v.property.1).trans ((graph_mem Y).mp v.property.2).symm⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  invFun u := ⟨Sum.elim u.val (X u.val),by
    have h := u.property
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero] at h
    exact ⟨rfl,h.symm⟩⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact congrFun ((graph_mem X).mp v.property.1) i
  right_inv _ := rfl

variable [Fintype α]

theorem graph_inter :
    finrank K ↥(graph X ⊓ graph Y) + finrank K (LinearMap.range (X-Y)) = Fintype.card α := by
  rw [(graph_inter_equiv X Y).finrank_eq,add_comm,
    LinearMap.finrank_range_add_finrank_ker,Module.finrank_pi]

theorem graph_dim : finrank K (graph X) = Fintype.card α := by
  have h := graph_inter X X
  rw [inf_idem,sub_self,LinearMap.range_zero,finrank_bot,add_zero] at h
  exact h

#print axioms graph_dim
#print axioms graph_disjoint
#print axioms graph_inter
end
end Harborth.EvenStage.Positive.Filtration
