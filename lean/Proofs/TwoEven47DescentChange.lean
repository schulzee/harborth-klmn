import TwoEven47DescentMoment
import TwoEven47DescentHalf
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 900000
variable {G : B1 a b} {T : Tail a b} {J : Poly a b}

private def adjust (T : Tail a b) (f : Poly a b) : Tail a b where
  e i := if i=0 then T.e i + f else T.e i
  r i := if i=0 then T.r i + f else T.r i
  recurs i := by
    cases i with
    | zero => simp only [↓reduceIte,Nat.succ_ne_zero]; rw [T.recurs 0,add_right_comm]
    | succ i => exact T.recurs _
  finite := by
    obtain ⟨n,hn⟩ := T.finite
    refine ⟨n+1,fun i hi => ?_⟩
    rw [if_neg (by omega),hn _ (by omega)]

theorem wzSmall : (wz : Poly a b) ∈ span a b (fun _ _ s t => s ≤ 1 ∧ t ≤ 1) := by
  rw [show (wz : Poly a b) = mono 1 1 0 0 + mono 1 0 0 1 +
    (mono 0 1 1 0 + mono 0 0 1 1) by simp [wz,mono];ring]
  repeat' first | apply Submodule.add_mem | apply mono_mem | omega

theorem Next.adjusted (H : Next G T J) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∃ S, Next G S J ∧ J = S.r 0 + rev (S.r 0) := by
  have s : rev (center T J) = center T J := by
    rw [center,rev,map_add,←rev,←rev,H.sym,rev_twice]
  have d : diag (center T J) = 0 := by
    rw [center,diag,map_add,map_add,←diag,←diag,←diag,H.alt ha hb,diag_rev,
      CharTwo.add_self_eq_zero,zero_add]
  obtain ⟨f,hf,e⟩ := split_half H.cen s d
  have e' : J = (adjust T f).r 0 + rev ((adjust T f).r 0) := by
    simp only [adjust,↓reduceIte,rev,map_add]
    rw [add_add_add_comm,←rev,←rev,← e,center,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  refine ⟨adjust T f,⟨⟨?_,?_⟩,?_,H.sym,H.vanJ⟩,e'⟩
  · intro i
    cases i with
    | zero =>
      exact Submodule.add_mem _ (H.size 0) (span_mono (by unfold dim; intros; omega) hf)
    | succ i => exact H.size _
  · intro i E hE
    cases i with
    | zero =>
      change M G (wz * (T.r 0 + f) * E) = _
      rw [mul_add,add_mul,map_add,H.van _ _ hE,zero_add]
      apply free_target
      rw [mul_assoc]
      have k : f * E ∈ span a b (fun _ _ s t => s+2<2*a ∧ t+2<2*b) :=
        span_mul hf hE (by unfold ordinary; intros;omega)
      exact span_mul wzSmall k (by intros;omega)
    | succ i => exact H.van _ _ hE
  · rw [center,← e',CharTwo.add_self_eq_zero]
    exact Submodule.zero_mem _

#print axioms Next.adjusted
