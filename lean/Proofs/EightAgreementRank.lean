import EightAgreementMap
namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {m n : ℕ}
set_option maxHeartbeats 2400000

open LinearMap Module
abbrev Test (K : Type) [Field K] := (Fin 2 → K) →ₗ[K] (Fin 6 → K)
variable {f g : Test K}
lemma rank_le (h : ∃ v ≠ 0, f v = 0) : finrank K (LinearMap.range f) ≤ 1 := by
  obtain ⟨v,hv,e⟩ := h
  have ne : LinearMap.ker f ≠ ⊥ := by
    intro z
    have mem : v ∈ LinearMap.ker f := e
    rw [z,Submodule.mem_bot] at mem
    contradiction
  have pos := mt Submodule.finrank_eq_zero.mp ne
  have b := f.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at b
  omega

lemma ker_le_one (ne : f ≠ 0) : finrank K (LinearMap.ker f) ≤ 1 := by
  have pos := mt Submodule.finrank_eq_zero.mp (mt LinearMap.range_eq_bot.mp ne)
  have b := f.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at b
  omega

lemma line_eq {X : Type} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    {U V : Submodule K X} (hu : finrank K U ≤ 1) (hv : finrank K V ≤ 1)
    {x : X} (ne : x ≠ 0) (h : x ∈ U) (k : x ∈ V) : U = V := by
  have e : U ⊓ V ≠ ⊥ := by
    intro eq
    have mem : x ∈ U ⊓ V := ⟨h,k⟩
    rw [eq,Submodule.mem_bot] at mem
    contradiction
  have pos := mt Submodule.finrank_eq_zero.mp e
  exact (Submodule.eq_of_le_of_finrank_eq inf_le_left
    (show finrank K ↥(U ⊓ V : Submodule K X) = finrank K U from le_antisymm
      (Submodule.finrank_mono inf_le_left) (by omega))).symm.trans
    (Submodule.eq_of_le_of_finrank_eq inf_le_right
      (le_antisymm (Submodule.finrank_mono inf_le_right) (by omega)))

lemma range_eq (nf : f ≠ 0) (ng : g ≠ 0)
    (hf : ∃ v ≠ 0, f v = 0) (hg : ∃ v ≠ 0, g v = 0)
    (diff : LinearMap.ker f ≠ LinearMap.ker g)
    (agree : ∃ v ≠ 0, f v = g v) : LinearMap.range f = LinearMap.range g := by
  obtain ⟨v,hv,e⟩ := agree
  have nz : f v ≠ 0 := by
    intro z
    exact diff (line_eq (ker_le_one nf) (ker_le_one ng) hv z (e.symm.trans z))
  exact line_eq (rank_le hf) (rank_le hg) nz ⟨v,rfl⟩ ⟨v,e.symm⟩
end
end Harborth.EvenStage.Eight
