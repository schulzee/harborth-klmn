import FourColumnBoundaryFlow

namespace Harborth.BasePaper.Spoke.Four
open Harborth.BasePaper.Spoke.NoPole Harborth.BasePaper.Pencil Harborth.ParallelSmallOdd
open Harborth.Paper1 Harborth.FourColumn Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {a n : ℕ}

open Harborth.Ribbon
variable {h : ℕ} (D : TripArc.Stars n 4 h)
def ribbon (K : Type) [Field K] : R4 K n :=
  fun r i t j => D.matrix K (.inl (r,i)) (.inl (t,j))

variable (φ : K →+* Fr K) (θ : Fr K)
lemma fixed (r i t j) : φ (ribbon D K r i t j) = cst K (ribbon D K r i t j) := by
  simp only [ribbon,TripArc.Stars.matrix,interaction,map_list_sum,List.map_map,Function.comp_def,
    Segment.score,Segment.above,Segment.below,map_add,apply_ite φ,apply_ite (cst K),map_one,map_zero]

lemma fill_red (v w : Port4 n → K) (hr : ∀ x, Red (θ * φ (v x)) (w x)) (i k x) :
    Red (θ * φ (fill i k v x)) (fill i k w x) := by
  have sum : Red (θ * φ (∑ t, v (.inr t))) (∑ t, w (.inr t)) := by
    rw [map_sum,mul_sum]
    exact Red.sum (fun _ => hr _)
  simp only [fill,LinearMap.coe_mk,AddHom.coe_mk,map_add,mul_add]
  apply Red.add
  · split
    · exact hr _
    · simpa using (Red.zero (K:=K))
  split
  · rw [map_add,mul_add]
    apply Red.add (hr _)
    split
    · exact sum
    · simpa using (Red.zero (K:=K))
  · simpa using (Red.zero (K:=K))

lemma flow_red (i k) (v w : Pt n → Port4 n → K)
    (hr : ∀ y x, Red (θ * φ (v y x)) (w y x)) (hz : flow (ribbon D K) i k v = 0) :
    flow (ribbon D K) i k w = 0 := by
  suffices Red (θ * φ (flow (ribbon D K) i k v)) (flow (ribbon D K) i k w) by
    exact this.at_zero (by rw [hz,map_zero,mul_zero])
  simp only [flow,LinearMap.coe_mk,AddHom.coe_mk,map_sum,mul_sum]
  refine Red.sum fun x => Red.sum fun y => ?_
  rw [map_mul,← mul_assoc,fixed D φ]
  exact (fill_red φ θ _ _ (hr y) i k x).mul (Red.const _)

lemma marg_red (v w : Pt n → Pt n → K)
    (hr : ∀ y x, Red (θ * φ (v y x)) (w y x)) (y x) :
    Red (θ * φ (takeMarg K n v y x)) (takeMarg K n w y x) := by
  cases x <;> simp only [takeMarg,LinearMap.coe_mk,AddHom.coe_mk,marg,map_sum,mul_sum]
  · exact Red.sum fun _ => hr y _
  · exact Red.sum fun _ => hr y _
#print axioms flow_red
end
end Harborth.BasePaper.Spoke.Four
