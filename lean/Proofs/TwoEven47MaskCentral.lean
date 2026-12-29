import TwoEven47MaskRule

/-! R95 v2 §10.4. Relate each central test to its reversal and select
the orientation with one nonmaximal target exponent. -/
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 (B1 K)
open MvPolynomial
noncomputable section
variable {a b : ℕ} {G : B1 a b} {D : Poly a b}

lemma central_reverse (ha : 2 ≤ a) (hb : 2 ≤ b) (hv : Vanish G D)
    (hr : rev D = D) (hf : D ∈ four a b (2*a-1) (2*b-1) (a+b-2) (a+b-2))
    {x y s t : ℕ} (hx : x<a) (hy : y<b) (hs : s<a) (ht : t<b) :
    M G (wz * D * mono x y s t) = M G (wz * D * mono s t x y) := by
  have hw : (wz : Poly a b) ∈ four a b 2 2 3 3 := by
    rw [show (wz : Poly a b) = mono 1 1 0 0 + mono 1 0 0 1 +
        mono 0 1 1 0 + mono 0 0 1 1 by simp [wz,mono];ring]
    unfold four
    repeat' apply Submodule.add_mem
    all_goals exact mono_mem (by decide)
  have hc : (mono x y s t : Poly a b) ∈ central a b := mono_mem ⟨hx,hy,hs,ht⟩
  have hwd : wz * D ∈ four a b (2*a) (2*b) (a+b) (a+b) :=
    span_mul hw hf (by intros;omega)
  have hm : wz * D * mono x y s t ∈ four a b (4*a-2) (4*b-2) (2*a+2*b-2) (2*a+2*b-2) :=
    span_mul hwd hc (by intros;omega)
  have hz : R G (wz * D * mono x y s t) = 0 := by
    rw [show wz * D * mono x y s t = xi * (eta * mono x y s t) * D by
      rw [show (wz : Poly a b) = xi*eta by rfl];ring,R_col G hv]
    apply col_eta_dvd
    exact ⟨xi * mono x y s t * D,by ring⟩
  have eq (f g : Poly a b) : rev (f*g) = rev f * rev g := map_mul (rename flip) _ _
  rw [mask_rule G hm (by exact ⟨eta*D*mono x y s t,by
    rw [show (wz : Poly a b) = xi*eta by rfl];ring⟩),eq,eq,rev_wz,hr,rev_mono] at hz
  exact CharTwo.add_eq_zero.mp hz

theorem central_nonmax (ha : 2 ≤ a) (hb : 2 ≤ b) (hv : Vanish G D) (hr : rev D = D)
    (hf : D ∈ four a b (2*a-1) (2*b-1) (a+b-2) (a+b-2))
    (hs : ∀ x y s t : ℕ, x<a → y<b → s+1<a → t<b → M G (wz * D * mono x y s t)=0)
    (ht : ∀ x y s t : ℕ, x<a → y<b → s<a → t+1<b → M G (wz * D * mono x y s t)=0) :
    ∀ x<a, ∀ y<b, ∀ s<a, ∀ t<b, ¬(x+1=a ∧ y+1=b ∧ s+1=a ∧ t+1=b) →
      M G (wz * D * mono x y s t)=0 := by
  intro x hx y hy s h t k hn
  by_cases m : s+1<a
  · exact hs x y s t hx hy m k
  by_cases n : t+1<b
  · exact ht x y s t hx hy h n
  rw [central_reverse ha hb hv hr hf hx hy h k]
  by_cases u : x+1<a
  · exact hs s t x y h k u hy
  exact ht s t x y h k hx (by omega)

#print axioms central_reverse
#print axioms central_nonmax
end
end Harborth.TwoEven47.Inject
