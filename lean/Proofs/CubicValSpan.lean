import CubicValDefs
import Mathlib.LinearAlgebra.Basis.VectorSpace
/-! Column-field separation in §6. A linear functional annihilating
the four high tests detects any coefficient outside their span. -/
namespace Harborth.BasePaper.Spoke.Cubic.Val
noncomputable section
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable (k) (ρ : Fin 4 → L) (r : L)

def InFour (x : L) : Prop := x ∈ Submodule.span k (Set.range ρ)

variable {k}
def Decomp (x : L) (a : k) (b : Fin 4 → k) :=
  x = a • r + ∑ j, b j • ρ j

variable {ρ r}
theorem decompose {x : L}
    (h : ∀ π : L →ₗ[k] k, (∀ j, π (ρ j) = 0) → π r = 0 → π x = 0) :
    ∃ (a : k) (b : Fin 4 → k), Decomp ρ r x a b := by
  let f : Option (Fin 4) → L := fun i => Option.elim i r ρ
  have m : x ∈ Submodule.span k (Set.range f) := by
    by_contra n
    obtain ⟨π,nz,ker⟩ := Submodule.exists_le_ker_of_notMem n
    have z (i) : π (f i) = 0 := ker (Submodule.subset_span (Set.mem_range_self i))
    exact nz (h π (fun j => z (some j)) (z none))
  obtain ⟨b,e⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp m
  rw [Fintype.sum_option] at e
  exact ⟨b none,fun j => b (some j),e.symm⟩

theorem select {ι : Type} [Nonempty ι] {x : ι → L}
    (bound : ∀ i, ∃ (a : k) (b : Fin 4 → k), Decomp ρ r (x i) a b)
    (detect : ∀ π : L →ₗ[k] k, (∀ j, π (ρ j) = 0) → (∀ i, π (x i) = 0) → π r = 0) :
    ∃ (i : ι) (a : k) (b : Fin 4 → k), Decomp ρ r (x i) a b ∧ a ≠ 0 := by
  by_cases h : InFour k ρ r
  · obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨a,b,e⟩ := bound i
    by_cases ne : a ≠ 0
    · exact ⟨i,a,b,e,ne⟩
    obtain ⟨c,eq⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp h
    refine ⟨i,1,b-c,?_,one_ne_zero⟩
    unfold Decomp at e ⊢
    simp only [Pi.sub_apply,sub_smul,Finset.sum_sub_distrib,eq,one_smul,not_ne_iff.mp ne,
      zero_smul,zero_add] at e ⊢
    rw [e]; abel
  obtain ⟨π,nz,ker⟩ := Submodule.exists_le_ker_of_notMem h
  have z (j) : π (ρ j) = 0 := ker (Submodule.subset_span (Set.mem_range_self j))
  obtain ⟨i,ni⟩ := not_forall.mp (mt (detect π z) nz)
  obtain ⟨a,b,e⟩ := bound i
  refine ⟨i,a,b,e,fun az => ni ?_⟩
  unfold Decomp at e
  simp [e,az,map_sum,z]

#print axioms select
end
end Harborth.BasePaper.Spoke.Cubic.Val

