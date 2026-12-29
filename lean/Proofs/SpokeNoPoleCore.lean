import ParallelSmallOddJoint

/-! Even-size descent in §5. Only the middle moment needs a column test. -/
namespace Harborth.BasePaper.Spoke.NoPole
open Harborth.ParallelSmallOdd Finset
noncomputable section
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem even_joint {d : ℕ} {x : Fin (2*d) → K} (hx : Function.Injective x)
    (D : Submodule K V) (A B : Fin (2*d) → V →ₗ[K] W) (E : V →ₗ[K] W)
    (sep : ∀ i v, v ∈ D → A i v = B i v + E v → v = 0)
    (M : Fin (2*d) → Fin (2*d) → V)
    (diag : ∀ i j, M i j ∈ D)
    (compat : ∀ i j, A i (M i j) = B j (M i j) + E (M i j))
    (total : ∀ r s, r+s+1 < 2*d → moment x M r s = 0)
    (left : ∀ i s, s+1 < d → ∑ j, wt x s j • M i j = 0)
    (right : ∀ j r, r+1 < d → ∑ i, wt x r i • M i j = 0)
    (middle : ∑ j, wt x (d-1) j • B j (∑ i, wt x (d-1) i • M i j) = 0) :
    ∀ i j, M i j = 0 := by
  let H i j := A i (M i j)
  let P i j := (M i j,H i j)
  have deg (r s : ℕ) (l : r+s+1 < 2*d) : moment x H r s = 0 := by
    by_cases low : s+1 < d
    · apply sum_eq_zero
      intro i _
      have h := congrArg (A i) (left i s low)
      simp only [map_sum,map_smul,map_zero] at h
      simp only [H,h,smul_zero]
    have eq : H = (fun i j => B j (M i j)) + (fun i j => E (M i j)) := by
      funext i j; exact compat i j
    rw [eq,show moment x ((fun i j => B j (M i j)) + (fun i j => E (M i j))) r s =
        moment x (fun i j => B j (M i j)) r s + moment x (fun i j => E (M i j)) r s by
          simp only [moment,Pi.add_apply,smul_add,sum_add_distrib],
      moment_map,total r s l,map_zero,add_zero,moment_flip]
    by_cases small : r+1 < d
    · apply sum_eq_zero
      intro j _
      have h := congrArg (B j) (right j r small)
      simp only [map_sum,map_smul,map_zero] at h
      rw [h,smul_zero]
    rw [show r = d-1 by omega,show s = d-1 by omega]
    simpa only [map_sum,map_smul,moment] using middle
  have z := descent hx (fun i => graph D (A i)) (fun j => graph D (B j + E))
    (by
      rintro i ⟨v,w⟩ ⟨e,a⟩ ⟨_,b⟩
      have t := sep i v e (a.symm.trans b)
      exact Prod.ext t (a.trans (by simp [t]))) P
    (fun i j => ⟨diag i j,rfl⟩) (fun i j => ⟨diag i j,compat i j⟩)
    (by
      intro r s e
      apply Prod.ext
      · simpa only [moment,P,Prod.fst_sum,Prod.smul_fst,Prod.fst_zero] using total r s (by omega)
      · simpa only [moment,P,Prod.snd_sum,Prod.smul_snd,Prod.snd_zero] using deg r s (by omega))
  exact fun i j => congrArg Prod.fst (z i j)

#print axioms even_joint
end
end Harborth.BasePaper.Spoke.NoPole
