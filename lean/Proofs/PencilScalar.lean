import PencilIndep
import PencilTransport
namespace Harborth.BasePaper.Pencil
open Harborth.Upper Harborth.TripArc Harborth.Ribbon
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {l m n a b c i j k : ℕ}
    (L : Nodes K l m n) (D : TripArc.Stars l m n)

variable {F : Type} [Field F] [Algebra F K] (L₀ : Nodes F l m n)

lemma dual_pair (f : AltIndex (h a b c) → K) (u : Module.Dual F K) (e d)
    (eq : ∀ e j, row L a b c e j = algebraMap F K (row L₀ a b c e j)) :
    atPair L₀ a b c (u ∘ f) e d = u (atPair L a b c f e d) := by
  unfold atPair pairing
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have m : hollow F _ (u ∘ f) i j = u (hollow K _ f i j) := by
    simp only [hollow,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,Function.comp_apply]
    split_ifs <;> simp
  rw [m,eq,eq,← map_mul,mul_comm (hollow K _ f i j),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

lemma scalar_joint (hp : Joint L₀ D a b c)
    (eq : ∀ e j, row L a b c e j = algebraMap F K (row L₀ a b c e j)) :
    Joint L D a b c := by
  rw [joint_iff] at hp ⊢
  intro f hf
  funext i
  change f i = 0
  by_contra hz
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_ne_zero F hz
  have e : u ∘ f = 0 := hp _ (by
    intro e d h
    rw [dual_pair L L₀ _ _ _ _ eq,hf e d h,map_zero])
  exact hu (congrFun e i)

theorem generic_joint [Algebra (ZMod 2) K] (h : AlgebraicIndependent (ZMod 2) (labels L))
    (hp : Joint (generic l m n) D a b c) : Joint L D a b c := by
  obtain ⟨φ,hφ⟩ := field_map L h
  let := φ.toAlgebra
  apply scalar_joint L D (generic l m n) hp
  intro e j
  change _ = φ _
  rcases e with ⟨i,t⟩ | (⟨t,k⟩ | ⟨k,i⟩) <;>
    simp only [row,ev,point,generic,map_pow,map_mul,map_div₀,hφ,labels,Sum.elim_inl,Sum.elim_inr]

#print axioms generic_joint
end
end Harborth.BasePaper.Pencil
