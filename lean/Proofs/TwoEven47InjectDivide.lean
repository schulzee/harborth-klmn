import TwoEven47InjectBounds
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
variable {G : B1 a b} {S : Tail a b} {J f : Poly a b} {i u w : ℕ}
variable {P Q : Pred}
def divided (S : Tail a b) : Tail a b where
    e := fun i => quot (S.r i) + v * quot (S.r (i+1))
    r := fun i => quot (S.r i)
    recurs := by intro i; rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
    finite := by
      obtain ⟨n,h⟩ := S.finite
      exact ⟨n,fun i hi => by rw [h i hi,quot_zero]⟩

theorem divided_eq (S : Tail a b) (i : ℕ) :
    wz * (divided S).e i = S.e i + low (S.r i) + v * low (S.r (i+1)) := by
  change wz * (quot (S.r i) + v * quot (S.r (i+1))) = _
  rw [mul_add,quot_eq,mul_left_comm wz v,quot_eq,mul_add]
  conv_lhs => enter [1,1]; rw [S.recurs i]
  rw [← add_assoc,add_right_comm (S.e i),add_assoc (S.e i + _),
    CharTwo.add_self_eq_zero,add_zero]

theorem v_shift (h : f ∈ span a b P)
    (k : ∀ x y s t, P x y s t → Q x y (1+s) (1+t)) : v * f ∈ span a b Q := by
  rw [show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
  apply span_map (LinearMap.mul (K a b) _ (mono 0 0 1 1)) h
  intro x y s t p
  change mono 0 0 1 1 * mono x y s t ∈ _
  rw [mono_mul,zero_add,zero_add]
  exact mono_mem (k _ _ _ _ p)


theorem divided_strong (ha : 2 ≤ a) (hb : 2 ≤ b) (H : Core G S J)
    (hx : xi ∣ J) (hy : eta ∣ J)
    (hX : PositiveX G S) (hY : PositiveY G S) : Strong G (divided S) := by
  have low' := low_mem ha hb H hx hy
  constructor
  · intro i
    have k : wz * (divided S).e i ∈ span a b
        (fun x y s t => x+i<a ∧ y+i<b ∧ s ≤ a ∧ t ≤ b) := by
      rw [divided_eq]
      refine Submodule.add_mem _ (Submodule.add_mem _ (span_mono ?_ (H.size i))
        (span_mono ?_ (low' i))) (v_shift (low' (i+1)) ?_) <;> unfold dim <;> intros <;> omega
    apply span_iff.mpr
    intro m hm
    have x := quotient_bound k m hm 0 (a-1-i) (by intros; omega)
    have y := quotient_bound k m hm 1 (b-1-i) (by intros; omega)
    exact ⟨by omega, by omega,
      quotient_bound k m hm 2 a (fun _ u => u.2.2.1),quotient_bound k m hm 3 b (fun _ u => u.2.2.2)⟩
  · intro i E hE
    change M G (wz * quot (S.r i) * E) = 0
    rw [quot_eq,add_mul,map_add,ordinary_test H.toRegular hX hY i E hE,zero_add]
    exact free_target G (span_mul (low' i) hE (by unfold dim ordinary; intros; omega))

theorem divided_deep (ha : 2 ≤ a) (hb : 2 ≤ b) (H : Core G S J)
    (hx : xi ∣ J) (hy : eta ∣ J) (e : J = wz*f) : center (divided S) f ∈ deep a b := by
  have l := low_mem ha hb H hx hy 0
  have h : wz * center (divided S) f ∈ central a b := by
    have q : wz * (divided S).r 0 = S.r 0 + low (S.r 0) := quot_eq _
    have id : wz * center (divided S) f = center S J + (low (S.r 0) + rev (low (S.r 0))) := by
      rw [center,mul_add,← e,mul_add,← rev_prod,q,center]
      simp only [rev,map_add]
      rw [add_add_add_comm (S.r 0) (low _),add_assoc J]
    rw [id]
    exact Submodule.add_mem _ H.cen (Submodule.add_mem _ (span_mono
      (by unfold dim; intros; omega) l) (span_rev l (by unfold dim; intros; omega)))
  apply span_iff.mpr
  intro m hm
  have x := quotient_bound h m hm 0 (a-1) (by intros; omega)
  have y := quotient_bound h m hm 1 (b-1) (by intros; omega)
  have z := quotient_bound h m hm 2 (a-1) (by intros; omega)
  have t := quotient_bound h m hm 3 (b-1) (by intros; omega)
  omega

#print axioms divided_strong
#print axioms divided_deep
end
end Harborth.TwoEven47.Inject
