import TwoEven47InjectProject
import Mathlib.Combinatorics.Nullstellensatz
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 900000

theorem diag_of_grid (ha : 2 ≤ a) (hb : 2 ≤ b) {f : Poly a b}
    (hf : f ∈ span a b (fun x y s t => x+s+2 ≤ 2*a ∧ y+t+2 ≤ 2*b))
    (hz : ∀ i p, tab f i p i p = 0) : diag f = 0 := by
  classical
  have h : diag f ∈ span a b (fun i j s t => i ≤ 2*a-1 ∧ j ≤ 2*b-1 ∧ s = 0 ∧ t = 0) := by
    apply span_map (rename ![0,1,0,1]).toLinearMap hf
    rintro i j s t ⟨h₁,h₂⟩
    change diag (mono i j s t) ∈ _
    rw [show diag (mono i j s t : Poly a b) = mono (i+s) (j+t) 0 0 by
      simp [mono,diag,rename_X,pow_add]; ring]
    exact mono_mem ⟨by omega,by omega,rfl,rfl⟩
  let S : Fin 4 → Finset (K a b) := ![univ.image s,univ.image u,{0},{0}]
  apply eq_zero_of_eval_zero_at_prod_finset _ S
  · have bound : ∀ i : Fin 4, degreeOf i (diag f) ≤ ![2*a-1,2*b-1,0,0] i := by
      intro i
      apply degreeOf_le_iff.mpr
      intro m hm
      obtain ⟨u,v,w,z⟩ := span_iff.mp h m hm
      fin_cases i <;> simp [u,v,w,z]
    intro i
    apply lt_of_le_of_lt (bound i)
    fin_cases i <;> simp [S,card_image_of_injective _ Ordered.s_injective,card_image_of_injective _ Ordered.u_injective,A] <;> omega
  · intro z hz'
    obtain ⟨p,_,hp⟩ := mem_image.mp (show z 0 ∈ univ.image s from hz' 0)
    obtain ⟨q,_,hq⟩ := mem_image.mp (show z 1 ∈ univ.image u from hz' 1)
    have e : z ∘ ![0,1,0,1] = ![s p,u q,s p,u q] := by
      funext i
      fin_cases i <;> simp [hp,hq]
    rw [diag,eval_rename,e,← aeval_eq_eval]
    simpa only [tab_apply] using hz q p

#print axioms diag_of_grid
