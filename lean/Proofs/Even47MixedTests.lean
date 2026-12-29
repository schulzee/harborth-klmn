import Even47Mixed
namespace Harborth.Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Finset Harborth.Even47.Cube LinearMap Limits
noncomputable section
variable {a d j l α β c t : ℕ} {D : B1 a d}
set_option maxHeartbeats 1200000

/-- L7.6 before summation over the first edge. The lifts are independent. -/
theorem local_limit (ha : 2 ≤ a) (hd : 2 ≤ d)
    {F₀ : U a d j × Fin a → K a d} {G₀ : U a d l × Fin d → K a d}
    (hF : F₀ ∈ (limitSpace D j).map left)
    (hG : G₀ ∈ ((limitSpace D l ⊓ ker left : Submodule (K a d) (EvalCoef a d l)).map right))
    (hα : α ≤ j+l) (hβ : β ≤ j+l) (p : A a) (i : A d) :
    ∑ r, ∑ q, coeffAt D α β p i r q * gridValue F₀ (s p) r q * gridValue G₀ (u i) r q = 0 := by
  obtain ⟨v,hv,rfl⟩ := hF
  obtain ⟨w,⟨hw,hk⟩,rfl⟩ := hG
  obtain ⟨f,P,hf,hP⟩ := lift_limit D j hv
  obtain ⟨g,Q,hg,hQ⟩ := lift_limit D l hw
  have mf : Matches f v P := hP
  have mg : Matches g w Q := hQ
  let z := eps (K a d)^(a-1)*adjusted (a:=a) (d:=d) (.inr i)^(a+d-1)
  have h := congrArg (fun x => z*x) (ext_local ha hd hf hg hα hβ p i)
  simp only [mul_sum,mul_zero] at h
  refine Red.eq_zero ?_ h
  apply Red.sum; intro r _
  apply Red.sum; intro q _
  rw [mul_left_comm,← wide_eq hk]
  exact ((Red.const _).mul (beforeA (by omega) mf p r q)).mul (beforeB mg i q r)

/-- R[J] in the slot order (u,s;v,Y). -/
def slotSum (D : B1 a d) (J : A d → A a → A d → A a → K a d) :=
  ∑ p, ∑ i, ∑ r, ∑ q, weight (s (d:=d)) p * weight (u (a:=a)) i *
    weight (s (d:=d)) r * weight (u (a:=a)) q * Path.entry D p i r q * J i p q r

theorem col_test (ha : 0 < a) (F₀ : col D c) (e : Fin a) (g : Fin (d+c)) (b : Fin (a+c)) :
    horizontal D (fun p q r => gridValue F₀.val (s p) r q * s p ^ e.val * u q ^ g.val *
      s r ^ b.val) = 0 :=
  separateA (D:=D) (j:=c+4) ha F₀.property.1 e ⟨g.val,by omega⟩ ⟨b.val,by omega⟩

theorem row_test (ha : 0 < a) (G₀ : row D t) (e : Fin d) (g : Fin (d+t)) (b : Fin (a+t)) :
    vertical D (fun i q r => gridValue G₀.val (u i) r q * u i ^ e.val * u q ^ g.val *
      s r ^ b.val) = 0 :=
  separateB (D:=D) (j:=t+4) ha G₀.property.1 e ⟨g.val,by omega⟩ ⟨b.val,by omega⟩

/-- L7.6, arbitrary source multiplier, with both strip factors retained. -/
theorem mixed_source (ha : 2 ≤ a) (hd : 2 ≤ d) (F₀ : col D c) (G₀ : row D t)
    (src : A d → A a → K a d) (hα : α ≤ c+t) (hβ : β ≤ c+t) :
    slotSum D (fun i p q r =>
      gridValue F₀.val (s p) r q * gridValue G₀.val (u i) r q *
        src i p * u q ^ β * s r ^ α) = 0 := by
  apply sum_eq_zero; intro p _
  apply sum_eq_zero; intro i _
  have h := local_limit (D:=D) (j:=c+4) (l:=t+4) (α:=α) (β:=β) ha hd
    F₀.property.1 G₀.property.1 (by omega) (by omega) p i
  rw [← mul_zero (weight (s (d:=d)) p * weight (u (a:=a)) i * src i p),← h]
  simp only [mul_sum,coeffAt]
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro q _
  ring

theorem mixed_test (ha : 2 ≤ a) (hd : 2 ≤ d) (F₀ : col D c) (G₀ : row D t)
    (m e : ℕ) (hα : α ≤ c+t) (hβ : β ≤ c+t) :
    slotSum D (fun i p q r =>
      gridValue F₀.val (s p) r q * gridValue G₀.val (u i) r q *
        u i ^ m * s p ^ e * u q ^ β * s r ^ α) = 0 := by
  refine Eq.trans (congrArg (slotSum D) ?_) (mixed_source ha hd F₀ G₀
    (fun i p => u i ^ m * s p ^ e) hα hβ)
  funext i p q r
  simp only [mul_assoc]

#print axioms local_limit
#print axioms col_test
#print axioms row_test
#print axioms mixed_source
#print axioms mixed_test
end
end Harborth.Even47.Ordered
