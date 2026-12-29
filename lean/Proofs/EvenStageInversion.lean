import SpokeNoPole
import PencilIndep
import EvenStageMain
import FiveRowTransferField

/-! Invert only the row coordinates after scaling by an independent parameter.
Evaluation at one splits the scaling map on the polynomial ring. -/
namespace Harborth.BasePaper.Spoke
open Harborth.Upper Pencil Polynomial NoPole
noncomputable section
variable {l m n : ℕ}

def scaleRow (v : V l m n) : (Field3 l m n)[X] :=
  match v with
  | .inl i => C ((generic l m n).s i) * Polynomial.X
  | .inr (.inl j) => C ((generic l m n).t j)
  | .inr (.inr k) => C ((generic l m n).w k)

theorem row_scale_map (l m n : ℕ) :
    ∃ φ : Field3 l m n →+* Fr (Field3 l m n),
      ∀ v, φ (gen v) = inc _ (scaleRow v) := by
  let K := Field3 l m n
  let g : Ring3 l m n →+* K[X] :=
    MvPolynomial.eval₂Hom (C.comp ((algebraMap (Ring3 l m n) K).comp MvPolynomial.C)) scaleRow
  have section_eq : (evalRingHom (1 : K)).comp g = algebraMap (Ring3 l m n) K := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [g]
    · intro v
      rcases v with i | (j|k) <;> simp [g,scaleRow,generic,gen,K]
  have inj : Function.Injective g := by
    apply Function.Injective.of_comp (g := g) (f := evalRingHom (1 : K))
    change Function.Injective ((evalRingHom (1 : K)).comp g)
    rw [section_eq]
    exact IsFractionRing.injective _ _
  let u := (inc K).comp g
  have hi : Function.Injective u := inc_inj.comp inj
  refine ⟨IsFractionRing.lift hi,fun v => ?_⟩
  rw [gen,IsFractionRing.lift_algebraMap]
  simp [u,g,K]

def invertRow (v : V l m n) : Field3 l m n :=
  match v with
  | .inl i => ((generic l m n).s i)⁻¹
  | .inr x => gen (.inr x)

theorem row_invert_map (l m n : ℕ) :
    ∃ ψ : Field3 l m n →+* Field3 l m n,
      ∀ v, ψ (gen v) = invertRow v := by
  have h : AlgebraicIndependent (ZMod 2) (@invertRow l m n) := by
    apply invert_indep (generic_indep l m n)
    rintro (i | (j|k))
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
  let g : Ring3 l m n →+* Field3 l m n :=
    (MvPolynomial.aeval (R:=ZMod 2) (@invertRow l m n)).toRingHom
  have hi : Function.Injective g := h
  refine ⟨IsFractionRing.lift hi,fun v => ?_⟩
  rw [gen,IsFractionRing.lift_algebraMap]
  exact MvPolynomial.aeval_X _ _

theorem row_inverse_map (a d h : ℕ) :
    ∃ φ : Base a d h →+* Fr (Base a d h),
    (∀ i, φ ((grid a d h).s i) = (δ _ * cst _ ((grid a d h).s i))⁻¹) ∧
    (∀ j, φ ((grid a d h).t j) = cst _ ((grid a d h).t j)) := by
  obtain ⟨ψ,hψ⟩ := row_invert_map (2*a+1) (2*d) (2*h+1)
  obtain ⟨φ,hφ⟩ := row_scale_map (2*a+1) (2*d) (2*h+1)
  refine ⟨φ.comp ψ,?_,?_⟩
  · intro i
    simp only [RingHom.comp_apply,grid,termGrid,generic,hψ,invertRow,map_inv₀,hφ,scaleRow,map_mul]
    exact congrArg Inv.inv (mul_comm _ _)
  · intro j
    simp only [RingHom.comp_apply,grid,termGrid,generic,hψ,invertRow,hφ,scaleRow]

theorem grid_row_independent (a d h : ℕ) : EvenStage.Tri.Independent (grid a d h).s := by
  intro i
  obtain ⟨D,eq⟩ := Five.pencil_velocity (l:=2*a+1) (m:=2*d) (n:=2*h+1)
    (Sum.elim (fun j => if i=j then 1 else 0) (fun _ => 0))
  exact ⟨D,fun j => eq (.inl j)⟩

#print axioms grid_row_independent
#print axioms row_inverse_map
end
end Harborth.BasePaper.Spoke
