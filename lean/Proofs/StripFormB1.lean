import StripTests
import StripParallelDefs

/-! Card 120, Definition 4. Pairwise orthogonality implies annihilation
of all test arrays with cyclic rows and columns. -/
namespace Harborth.BasePaper.Pencil.Strip
open Harborth.Upper Harborth.Ribbon Finset
noncomputable section
variable {K : Type} [Field K] {l m n : ℕ}

def cycles (K : Type) [Field K] (l m n : ℕ) : Submodule K (Edge l m n → K) where
  carrier := {x | cycle PL.first PL.lastV x}
  zero_mem' := by simp [cycle]
  add_mem' := by intro x y hx hy; exact cyc_add hx hy
  smul_mem' := by intro c x hx; exact TripArc.Stars.cycle_mul hx c

lemma of_products (R : Edge l m n → Edge l m n → K)
    (h : ∀ x y, cycle PL.first PL.lastV x → cycle PL.first PL.lastV y →
      ∑ e, ∑ d, x e * y d * R e d = 0)
    (Ψ : Edge l m n → Edge l m n → K)
    (rows : ∀ e, cycle PL.first PL.lastV (Ψ e))
    (cols : ∀ d, cycle PL.first PL.lastV (fun e => Ψ e d)) :
    ∑ e, ∑ d, Ψ e d * R e d = 0 := by
  classical
  let Z := cycles K l m n
  obtain ⟨p,hp⟩ := Z.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Z.subtype_injective)
  let u := fun i : Edge l m n => p (Pi.single i 1)
  have expand (e d) : Ψ e d = ∑ i, (u i).val e * Ψ i d := by
    let v : Z := ⟨fun i => Ψ i d,cols d⟩
    have eq : (∑ i, Ψ i d • (Pi.single i 1 : Edge l m n → K)) = v.val := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply,v]
    have fixed : p v.val = v := DFunLike.congr_fun hp v
    rw [← eq,map_sum] at fixed
    simp only [map_smul] at fixed
    have he := congrArg (fun z : Z => z.val e) fixed
    simpa [u,v,Submodule.coe_sum,Finset.sum_apply,mul_comm] using he.symm
  conv_lhs => enter [2,e,2,d]; rw [expand]
  simp only [sum_mul]
  conv_lhs => enter [2,e]; rw [sum_comm]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => h (u i).val (Ψ i) (u i).property (rows i)

#print axioms of_products
end
end Harborth.BasePaper.Pencil.Strip
