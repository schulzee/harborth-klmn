import ThreeOdd47Shift

namespace Harborth.ThreeOdd47.Mixed
open Finset Module LinearMap
noncomputable section
variable {l m k j : ℕ} {Z : Type} [Field Z]
abbrev Trace (k j : ℕ) := Fin (k-1-2*j) × Fin k
abbrev Block (l m k j : ℕ) := Box (l-j) (m-j) k
def collapse (e : l+m=k) (i : Block l m k j) : Trace k j :=
  (⟨i.1.val+i.2.1.val,by omega⟩,i.2.2)

def traceMap (Z : Type) [Field Z] (j : ℕ) (e : l+m=k) : (Block l m k j → Z) →ₗ[Z] (Trace k j → Z) where
  toFun f := ∑ i, Pi.single (collapse e i) (f i)
  map_add' := by intros; simp [Pi.single_add,sum_add_distrib]
  map_smul' := by intros; funext z; simp [Finset.sum_apply,Pi.single_apply,mul_sum,mul_ite]

variable (e : l+m=k)
theorem trace_single (i : Block l m k j) (x : Z) :
    traceMap Z j e (Pi.single i x) = Pi.single (collapse e i) x := by
  change ∑ r : Block l m k j, (Pi.single (collapse e r) ((Pi.single i x : (Block l m k j → Z)) r) : Trace k j → Z) = _
  rw [sum_eq_single i]
  · simp
  · intro r _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem trace_surj (hj : j < min l m) : Function.Surjective (traceMap Z j e) := by
  have hc : Function.Surjective (collapse (j:=j) e) := by
    rintro ⟨t,r⟩
    refine ⟨(⟨min t.val (l-j-1),by omega⟩,⟨t.val-(l-j-1),by omega⟩,r),?_⟩
    apply Prod.ext
    · apply Fin.ext
      simp only [collapse]
      omega
    · rfl
  choose v hv using hc
  intro g
  refine ⟨∑ r, Pi.single (v r) (g r),?_⟩
  simp only [map_sum,trace_single,hv]
  funext r
  simp [Finset.sum_apply,Pi.single_apply]

variable [CharP Z 2]
theorem trace_shift (f : (Block l m k (j+1) → Z)) : traceMap Z j e (shift Z l m k j f) = 0 := by
  change traceMap Z j e (∑ i, (Pi.single (raiseX i) (f i) + Pi.single (raiseY i) (f i))) = _
  simp only [map_sum,map_add,trace_single]
  refine sum_eq_zero fun i _ => ?_
  have eq : collapse e (raiseX i) = collapse e (raiseY i) := by
    apply Prod.ext
    · apply Fin.ext
      simp only [collapse,raiseX,raiseY]
      omega
    · rfl
  rw [eq]
  funext r
  rw [Pi.add_apply,CharTwo.add_self_eq_zero,Pi.zero_apply]


theorem division (hi : Function.Injective (shift Z l m k j)) :
    LinearMap.ker (traceMap Z j e) = LinearMap.range (shift Z l m k j) := by
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨f,rfl⟩
    exact trace_shift e f
  · rw [finrank_range_of_inj hi]
    by_cases hj : j < min l m
    · have t := (traceMap Z j e).finrank_range_add_finrank_ker
      rw [range_eq_top.mpr (trace_surj e hj),finrank_top] at t
      have u : Fintype.card (Trace k j) + Fintype.card (Block l m k (j+1)) =
          Fintype.card (Block l m k j) := by
        simp only [Trace,Block,Box,Fintype.card_prod,Fintype.card_fin]
        rw [show l-j = (l-(j+1))+1 by omega,show m-j = (m-(j+1))+1 by omega,
          show k-1-2*j=(l-(j+1))+(m-(j+1))+1 by omega]
        ring
      rw [finrank_pi,finrank_pi,← u] at t
      rw [finrank_pi]
      exact le_of_eq (Nat.add_left_cancel t)
    have empty : IsEmpty (Block l m k j) := ⟨fun p => by
      have h₁ := p.1.isLt
      have h₂ := p.2.1.isLt
      omega⟩
    rw [finrank_zero_of_subsingleton]
    exact Nat.zero_le _

#print axioms division
end
end Harborth.ThreeOdd47.Mixed
