import TwoEven47MixExtend
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path

variable {k : ℕ} {D : B1 a d} {z z' : ℕ → Slot a d}

namespace Mix

lemma split (z : ℕ → Slot a d) {i : ℕ} (hi : i ≤ j) :
    tail j i z = z i + V a d * tail j (i+1) z := by
  unfold tail
  rw [show j+1-i = j+1-(i+1)+1 by omega,sum_range_succ',mul_sum]
  simp only [pow_zero,one_mul,Nat.add_zero,pow_succ',mul_assoc]
  rw [add_comm]
  congr 1
  apply sum_congr rfl;intro h _
  rw [show i+(h+1)=i+1+h by omega]

lemma twice (x : Slot a d) : x + x = 0 := by
  funext i p q r;simp [CharTwo.add_self_eq_zero]

lemma change_zero (x y : ℕ → Slot a d) (same : ∀ i, 0 < i → x i = y i) :
    tail j 0 x + tail j 0 y = x 0 + y 0 := by
  rw [split x (by omega),split y (by omega)]
  have h : tail j 1 x = tail j 1 y := by
    unfold tail
    apply sum_congr rfl;intro i _
    rw [same _ (by omega)]
  rw [zero_add,h,add_add_add_comm,twice,add_zero]

lemma eta_box {J : Slot a d} {P : Powers → Prop} (h : J ∈ spanOf P)
    (le : ∀ e, P e → e.s < a+j ∧ e.u+1 < d+j ∧ e.y < a ∧ e.v < d) :
    eta a d * J ∈ spanOf (box a d j) := by
  induction h using Submodule.span_induction with
  | mem X h =>
    obtain ⟨e,he,rfl⟩ := h
    have eq : eta a d * mono e =
        mono ⟨e.u+1,e.s,e.v,e.y⟩ + mono ⟨e.u,e.s,e.v+1,e.y⟩ := by
      funext i p q r;simp only [eta,mono,Pi.mul_apply,Pi.add_apply,pow_succ];ring
    rw [eq]
    have := le e he
    apply Submodule.add_mem <;> apply mon_mem <;> simp only [box] <;> omega
  | zero => simp
  | add _ _ _ _ i k => rw [mul_add];exact Submodule.add_mem _ i k
  | smul _ _ _ i => rw [mul_smul_comm];exact Submodule.smul_mem _ _ i

lemma xi_corr (hk : 0 < k) {J : Slot a d} (h : J ∈ spanOf (deltaA a d)) :
    Special.xi a d * J ∈ spanOf (boxB a d k) := by
  induction h using Submodule.span_induction with
  | mem X h =>
    obtain ⟨e,he,rfl⟩ := h
    have eq : Special.xi a d * mono e =
        mono ⟨e.u,e.s+1,e.v,e.y⟩ + mono ⟨e.u,e.s,e.v,e.y+1⟩ := by
      funext i p q r;simp only [Special.xi,mono,Pi.mul_apply,Pi.add_apply,pow_succ];ring
    rw [eq]
    unfold deltaA at he
    apply Submodule.add_mem <;> apply mon_mem <;> simp only [boxB] <;> omega
  | zero => simp
  | add _ _ _ _ i k => rw [mul_add];exact Submodule.add_mem _ i k
  | smul _ _ _ i => rw [mul_smul_comm];exact Submodule.smul_mem _ _ i

lemma corrections {A B : Slot a d} (ha : A ∈ spanOf (deltaA a d))
    (hb : B ∈ spanOf (deltaB a d)) :
    M D (wz a d * A * B) = 0 := by
  refine bilinear _ ?_ ha hb
  intro e he f hf
  rw [four_terms]
  unfold deltaA at he
  unfold deltaB at hf
  have t (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) : M D (mono (shiftP e f i j)) = 0 := by
    apply free; simp only [short,shiftP]; omega
  simp only [map_add,t 0 0 (by decide) (by decide), t 0 1 (by decide) (by decide),
    t 1 0 (by decide) (by decide),t 1 1 (by decide) (by decide),add_zero]
#print axioms corrections

lemma raw (A : ReadyA D j z) (B : ReadyB D k z') (hj : 0 < j) (hk : 0 < k)
    (sb : ∀ i, i ≤ k → z' i ∈ spanOf (ShapeB a d k i)) (hA : extendA A) :
    M D (wz a d * tail j 0 A.e * tail k 0 z') = 0 := by
  obtain ⟨U,hu,test,mem,diag⟩ := hA
  have hm (n) : U (n+1) + V a d * U n ∈ spanOf (boxB a d k) := by
    refine (show spanOf (boxB a d 1) ≤ spanOf (a:=a) (d:=d) (boxB a d k) from ?_) (mem n)
    apply Submodule.span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    apply mon_mem
    unfold boxB at *;omega
  have go (i : ℕ) (hi : i ≤ k+1) (n : ℕ) :
      M D (U n * (eta a d * tail k i z')) = 0 := by
    induction hi using Nat.decreasingInduction generalizing n with
    | self => simp [tail]
    | of_succ i hi ih =>
      have ik : i ≤ k := by omega
      have eq : tail k (i+1) B.e = tail k (i+1) z' := by
        unfold tail
        apply sum_congr rfl;intro h _
        rw [B.same _ (by omega)]
      have first := test n _ (eta_box (sb i ik) (by unfold ShapeB;intros;omega))
        (by intros;simp [eta,CharTwo.add_self_eq_zero])
      have second : M D ((U (n+1) + V a d * U n) * (eta a d * tail k (i+1) z')) = 0 := by
        by_cases h : i+1 ≤ k
        · rw [mul_comm,← eq]
          exact B.general _ h _ (hm n) (diag n)
        simp [tail,show k+1-(i+1)=0 by omega]
      rw [add_mul,map_add,ih,zero_add] at second
      rw [split z' ik,mul_add,mul_add,map_add,first,zero_add]
      convert second using 2
      ring
  have z0 := go 0 (by omega) 0
  rw [hu] at z0
  rw [show wz a d = Special.xi a d * eta a d by rfl]
  convert z0 using 2
  ring

#print axioms raw
end Mix

theorem mixed_zero (A : ReadyA D j z) (B : ReadyB D k z') (hj : 0 < j) (hk : 0 < k)
    (_ha : 2 ≤ a) (_hd : 2 ≤ d) (_sa : ∀ i, i ≤ j → z i ∈ spanOf (ShapeA a d j i))
    (sb : ∀ i, i ≤ k → z' i ∈ spanOf (ShapeB a d k i)) (hA : extendA A) :
    M D (wz a d * tail j 0 z * tail k 0 z') = 0 := by
  have ha : tail j 0 A.e + tail j 0 z ∈ spanOf (deltaA a d) := by
    rw [Mix.change_zero _ _ A.same]
    exact A.correction
  have hb : tail k 0 B.e + tail k 0 z' ∈ spanOf (deltaB a d) := by
    rw [Mix.change_zero _ _ B.same]
    exact B.correction
  have ht : M D (wz a d * (tail j 0 A.e + tail j 0 z) * tail k 0 B.e) = 0 := by
    have h := B.general 0 (by omega) _ (Mix.xi_corr hk ha)
      (by intros;simp [Special.xi,CharTwo.add_self_eq_zero])
    rw [show wz a d = Special.xi a d * eta a d by rfl]
    convert h using 2
    ring
  have h := Mix.corrections (D:=D) ha hb
  rw [mul_add _ (tail k 0 B.e),map_add,ht,zero_add,mul_add,add_mul,map_add,Mix.raw A B hj hk sb hA,zero_add] at h
  exact h

#print axioms mixed_zero
end
end Harborth.TwoEven47.Positive
