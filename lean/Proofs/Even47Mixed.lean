import Even47LeadingTests
import Even47CubeIdentity
import Even47Domain
namespace Harborth.Even47.Limits
open Finset Module LinearMap
noncomputable section
variable {k L I J : Type} [Field k] [Field L] [Fintype I] [Fintype J]

/-- No extra kernel vectors modulo the span of the extended old kernel. -/
theorem ker_span (φ : k →+* L) (M : Matrix J I k) :
    ker (M.map φ).mulVecLin = Submodule.span L
      (Set.range fun x : ker M.mulVecLin => φ ∘ (x : I → k)) := by
  let S := ker M.mulVecLin
  let b := finBasis k S
  let B : Matrix I (Fin (finrank k S)) k := Matrix.of (fun i r => (b r).val i)
  have eq : range B.mulVecLin = S := by
    rw [Matrix.range_mulVecLin,show B.col = S.subtype ∘ b by rfl,
      Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]
  have sub : range (B.map φ).mulVecLin ≤ Submodule.span L
      (Set.range fun x : ker M.mulVecLin => φ ∘ (x : I → k)) := by
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨b i,rfl⟩
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    apply mem_ker.mpr
    funext r
    rw [Matrix.mulVecLin_apply,← φ.map_mulVec]
    have h := congrFun (mem_ker.mp x.property) r
    rw [Matrix.mulVecLin_apply] at h
    rw [h,Pi.zero_apply,map_zero]; rfl
  · apply le_trans _ (Submodule.finrank_mono sub)
    rw [extend_nullity]
    change finrank k S ≤ (B.map φ).rank
    rw [extend_rank]
    change finrank k S ≤ finrank k (range B.mulVecLin)
    rw [eq]

open Harborth.EvenStage.OrderOne.Shift Harborth.Even47.Cube
variable {a d j l α β : ℕ} {D : B1 a d}
set_option maxHeartbeats 1400000

theorem before_ext (f : Coef a d j) (t : T a d) (r : A a) (q : A d) :
    before (Even47.extend a d ∘ f) t r q = Even47.extend a d (value f r q (lam t)) := by
  simp only [before,value,Box,U,Fintype.sum_prod_type,map_sum,map_mul,map_pow,ext_s,ext_u,
    Function.comp_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem before_add (f g : LiftCoef a d j) (t : T a d) (r : A a) (q : A d) :
    before (f+g) t r q = before f t r q + before g t r q := by
  simp only [before,Pi.add_apply,mul_add,sum_add_distrib]

theorem before_smul (x : Fr (K a d)) (f : LiftCoef a d j) (t : T a d) (r : A a) (q : A d) :
    before (x • f) t r q = x * before f t r q := by
  simp only [before,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def coeffAt (D : B1 a d) (α β : ℕ) (p : A a) (i : A d) (r : A a) (q : A d) :=
  weight (s (d:=d)) r * weight (u (a:=a)) q * s r ^ α * u q ^ β *
    Path.entry (k:=K a d) D p i r q

theorem ext_local (ha : 2 ≤ a) (hd : 2 ≤ d)
    {f : LiftCoef a d j} {g : LiftCoef a d l}
    (hf : f ∈ ker ((allRows D j).map (Even47.extend a d)).mulVecLin)
    (hg : g ∈ ker ((allRows D l).map (Even47.extend a d)).mulVecLin)
    (hα : α ≤ j+l) (hβ : β ≤ j+l) (p : A a) (i : A d) :
    ∑ r, ∑ q, algebraMap (K a d) (Fr (K a d)) (coeffAt D α β p i r q) *
      before f (.inl p) r q * before g (.inr i) r q = 0 := by
  rw [ker_span,common_ker] at hf hg
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    have h := congrArg (Even47.extend a d) (local_full ha hd x.property y.property hα hβ p i)
    simp only [Path.applyGrid,weighted,Path.entry,weight,map_sum,map_mul,map_pow,map_prod,
      map_inv₀,map_add,ext_s,ext_u,ext_F,map_zero] at h
    refine Eq.trans ?_ h
    simp only [coeffAt,before_ext,Path.entry,weight,map_mul,map_pow,map_prod,map_inv₀,map_add]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  | zero_left => simp [before]
  | zero_right => simp [before]
  | add_left _ _ _ _ _ _ h k => simp only [before_add,mul_add,add_mul,sum_add_distrib,h,k,add_zero]
  | add_right _ _ _ _ _ _ h k => simp only [before_add,mul_add,sum_add_distrib,h,k,add_zero]
  | smul_left x _ _ _ _ h =>
    simp_rw [before_smul]
    rw [← mul_zero x,← h]
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  | smul_right x _ _ _ _ h =>
    simp_rw [before_smul]
    rw [← mul_zero x,← h]
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

#print axioms ext_local
end
end Harborth.Even47.Limits
