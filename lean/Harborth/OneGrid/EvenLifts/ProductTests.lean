import Harborth.OneGrid.EvenLifts.Recover
import Harborth.OneGrid.EvenSpace.Api

/-!
# One grid: lifts for an even grid: ProductTests
Paper: Section `sec:lifts`.
Parts: ProductBase, ProductSelf, ProductBoth, Central, MixExtend, Mix, ProductFree, ProductTests.
Last result: `tests`.
-/

/-! ### ProductBase -/
section
namespace Harborth.EvenGrid.Positive
open Common Common.Ordered Common.Path Finset Special
noncomputable section
variable {a d j k i : ℕ} {D : B1 a d} {z w : ℕ → Slot a d}
set_option maxHeartbeats 1200000

theorem short_product {P Q : Powers → Prop} {J L : Slot a d}
    (hJ : J ∈ spanOf P) (hL : L ∈ spanOf Q)
    (ok : ∀ e, P e → ∀ f, Q f → e.y+f.y+3 ≤ 2*a ∧ e.v+f.v+3 ≤ 2*d) :
    M D (wz a d * J * L) = 0 := by
  refine bilinear _ ?_ hJ hL
  intro e he f hf
  have h := ok e he f hf
  have t (u v : ℕ) (hu : u ≤ 1) (hv : v ≤ 1) :
      M D (mono (shiftP e f u v)) = 0 := by
    apply free; simp only [short,shiftP]; omega
  rw [four_terms,map_add,map_add,map_add,t 0 0 (by decide) (by decide),t 0 1 (by decide) (by decide),
    t 1 0 (by decide) (by decide),t 1 1 (by decide) (by decide)]
  simp

theorem tail_split_prod (j i : ℕ) (z : ℕ → Slot a d) (hi : i ≤ j+1) :
    tail j 0 z = (∑ h ∈ range i, V a d ^ h * z h) + V a d ^ i * tail j i z := by
  simp only [tail,Nat.sub_zero,zero_add]
  conv_lhs => rw [← Nat.add_sub_of_le hi, sum_range_add]
  simp only [mul_sum,pow_add,mul_assoc]

theorem prod_correction {e : ℕ → Slot a d} (same : ∀ i, 0 < i → e i = z i) :
    tail j 0 z = tail j 0 e + (e 0 + z 0) := by
  rw [tail_split_prod j 1 z (by omega),tail_split_prod j 1 e (by omega)]
  have h : tail j 1 e = tail j 1 z := by
    unfold tail
    exact sum_congr rfl fun i _ => by rw [same _ (by omega)]
  rw [h,sum_range_one,sum_range_one,pow_zero,one_mul,one_mul]
  have eq : e 0 + e 0 = 0 := by funext q p t r; exact CharTwo.add_self_eq_zero _
  linear_combination -eq

end
end Harborth.EvenGrid.Positive
end

/-! ### ProductSelf -/
section
namespace Harborth.EvenGrid.Positive
open Common Common.Ordered Common.Path Finset Special Grid
noncomputable section
variable {a d j k i : ℕ} {D : B1 a d} {z w : ℕ → Slot a d}
set_option maxHeartbeats 1200000

theorem like_product {e : ℕ → Slot a d} {P : ℕ → Powers → Prop}
    {C : Powers → Prop} (hs : ∀ i, 0 < i → e i = z i)
    (hc : e 0 + z 0 ∈ spanOf C)
    (hz : ∀ i, i ≤ j → z i ∈ spanOf (P i))
    (hd : ∀ f, C f → f.y < a ∧ f.v < d)
    (hp : ∀ i, i ≤ j → ∀ f, P i f → f.y < a ∧ f.v < d)
    {f : Powers} (hf : f.y+2 ≤ a ∧ f.v+2 ≤ d ∧ f.y+i < a ∧ f.v+i < d)
    (test : i ≤ j → M D (wz a d * tail j i e * mono (raise i f)) = 0) :
    M D (wz a d * tail j 0 z * mono f) = 0 := by
  rw [prod_correction hs,mul_add,add_mul,map_add]
  have cf : M D (wz a d * (e 0 + z 0) * mono f) = 0 := by
    refine short_product hc (mon_mem f (P := fun g => g = f) rfl) ?_
    rintro g hg _ rfl
    have := hd g hg
    omega
  rw [cf,add_zero]
  let n := min i (j+1)
  rw [tail_split_prod j n e (min_le_right ..),mul_add,add_mul,map_add]
  have lo : M D (wz a d * (∑ h ∈ range n, V a d ^ h * e h) * mono f) = 0 := by
    rw [mul_sum,sum_mul,map_sum]
    apply sum_eq_zero
    intro h hh
    have lt := mem_range.mp hh
    unfold n at lt
    have box : e h ∈ spanOf (fun g => g.y < a ∧ g.v < d) := by
      by_cases h0 : h = 0
      · subst h
        have hh' := Submodule.add_mem _ (lift_span hd hc) (lift_span (hp 0 (by omega)) (hz 0 (by omega)))
        have eq : z 0 + z 0 = 0 := by funext q p t r; exact CharTwo.add_self_eq_zero _
        rwa [add_assoc,eq,add_zero] at hh'
      rw [hs _ (by omega)]
      exact lift_span (hp h (by omega)) (hz h (by omega))
    generalize e h = E at box ⊢
    induction box using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨r,hr,rfl⟩ := hg
      rw [V_power]
      refine short_product (mon_mem _ (P := fun g => g = raise h r) rfl)
        (mon_mem _ (P := fun g => g = f) rfl) ?_
      rintro _ rfl _ rfl
      simp only [raise];omega
    | zero => simp
    | add _ _ _ _ x y => rw [mul_add,mul_add,add_mul,map_add,x,y,add_zero]
    | smul c _ _ x => rw [mul_smul_comm,mul_smul_comm,smul_mul_assoc,map_smul,x,smul_zero]
  rw [lo,zero_add]
  by_cases le : i ≤ j
  · rw [show n = i by unfold n;omega]
    have t := test le
    rw [← V_power] at t
    convert t using 2 <;> ring
  · rw [show n = j+1 by unfold n;omega]
    simp [tail]

end
end Harborth.EvenGrid.Positive
end

/-! ### ProductBoth -/
section
namespace Harborth.EvenGrid.Positive
open Common Common.Ordered Common.Path Finset Special
noncomputable section
variable {a d j k i : ℕ} {D : B1 a d} {z w : ℕ → Slot a d}
set_option maxHeartbeats 1200000

theorem over_reverse {P : ℕ → Powers → Prop} {J : Slot a d}
    (hw : ∀ i, i ≤ k → w i ∈ spanOf (P i))
    (ok : ∀ i, i ≤ k → ∀ g, P i g →
      M D (wz a d * J * mono (raise i g).flip) = 0) :
    M D (wz a d * J * rev (tail k 0 w)) = 0 := by
  change M D (wz a d * J * flipMap a d (tail k 0 w)) = 0
  simp only [tail,Nat.sub_zero,zero_add,map_sum,mul_sum]
  apply sum_eq_zero
  intro i hi
  have h : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  have e := hw i h
  generalize w i = E at e ⊢
  induction e using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g,hg,rfl⟩ := hf
    rw [V_power]
    change M D (wz a d * J * rev (mono _)) = 0
    rw [rev_mono]
    exact ok i h g hg
  | zero => simp
  | add _ _ _ _ x y => rw [mul_add,map_add,mul_add,map_add,x,y,add_zero]
  | smul c _ _ x => rw [mul_smul_comm,map_smul,mul_smul_comm,map_smul,x,smul_zero]

theorem selfA (R : ReadyA D j z) (hz : ∀ i, i ≤ j → z i ∈ spanOf (ShapeA a d j i))
    (hk : 0 < k) (hw : ∀ i, i ≤ k → w i ∈ spanOf (ShapeA a d k i)) :
    M D (wz a d * tail j 0 z * rev (tail k 0 w)) = 0 := by
  refine over_reverse hw ?_
  intro i hi g hg
  refine like_product (i:=i) R.same R.correction hz ?_ ?_ ?_ ?_
  · unfold deltaA; intros; omega
  · unfold ShapeA; intros; omega
  · unfold ShapeA at hg; simp only [Powers.flip,raise]; omega
  · intro le
    apply R.tests i le
    unfold ShapeA at hg
    simp only [testA,Powers.flip,raise]
    omega

theorem selfB (R : ReadyB D j z) (hz : ∀ i, i ≤ j → z i ∈ spanOf (ShapeB a d j i))
    (hk : 0 < k) (hw : ∀ i, i ≤ k → w i ∈ spanOf (ShapeB a d k i)) :
    M D (wz a d * tail j 0 z * rev (tail k 0 w)) = 0 := by
  refine over_reverse hw ?_
  intro i hi g hg
  refine like_product (i:=i) R.same R.correction hz ?_ ?_ ?_ ?_
  · unfold deltaB; intros; omega
  · unfold ShapeB; intros; omega
  · unfold ShapeB at hg; simp only [Powers.flip,raise]; omega
  · intro le
    apply R.tests i le
    unfold ShapeB at hg
    simp only [testB,Powers.flip,raise]
    omega

end
end Harborth.EvenGrid.Positive
end

/-! ### Central -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Ordered Common.Path
noncomputable section
variable {a d j : ℕ} {D : B1 a d} {z : ℕ → Slot a d}
open Grid
set_option maxHeartbeats 950000

private theorem tail_delta {e : ℕ → Slot a d} (h : ∀ i, 0 < i → e i = z i) :
    tail j 0 e + (e 0 + z 0) = tail j 0 z := by
  simp only [tail,Nat.sub_zero,sum_range_succ',zero_add,pow_zero,one_mul,h _ (Nat.succ_pos _)]
  have h0 : e 0 + e 0 = 0 := by
    funext q p t r
    exact CharTwo.add_self_eq_zero _
  rw [add_assoc,← add_assoc (e 0),h0,zero_add]

private theorem mono_test {P : Powers → Prop} {J L : Slot a d}
    (h : ∀ f, P f → M D (J * mono f) = 0) (hl : L ∈ spanOf P) :
    M D (J * L) = 0 := by
  induction hl using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f,hf,rfl⟩ := hx
    exact h f hf
  | zero => simp
  | add _ _ _ _ hx hy => rw [mul_add,map_add,hx,hy,add_zero]
  | smul _ _ _ hx => rw [mul_smul_comm,map_smul,hx,smul_zero]

private theorem left_fringe {J L : Slot a d} (h : J ∈ BSpace a d) (g : L ∈ center D) :
    form D J L = 0 := by
  have h' : J ∈ coreSpace a d ⊔ BSpace a d := Submodule.mem_sup_right h
  have sub : center D ≤ LinearMap.ker (form D J) := by
    refine sup_le ?_ ?_
    · intro v hv
      exact LinearMap.mem_ker.mpr (Grid.free D h' ((show coreSpace a d ⊔ middleA D ≤
        coreSpace a d ⊔ ASpace a d from sup_le_sup le_rfl inf_le_left) hv))
    · intro v hv
      exact LinearMap.mem_ker.mpr (B_test hv h')
  exact LinearMap.mem_ker.mp (sub g)

private theorem right_fringe {J L : Slot a d} (h : J ∈ center D) (g : L ∈ ASpace a d) :
    form D J L = 0 := by
  have g' : L ∈ coreSpace a d ⊔ ASpace a d := Submodule.mem_sup_right g
  have free' : coreSpace a d ⊔ BSpace a d ≤ LinearMap.ker ((form D).flip L) :=
    by
      intro x hx
      rw [LinearMap.mem_ker,LinearMap.flip_apply]
      exact Grid.free D hx g'
  have mid : middleA D ≤ LinearMap.ker ((form D).flip L) :=
    by
      intro x hx
      rw [LinearMap.mem_ker,LinearMap.flip_apply]
      exact A_test hx (Submodule.mem_sup_left g')
  have sub : center D ≤ LinearMap.ker ((form D).flip L) :=
    sup_le (sup_le (le_sup_left.trans free') mid) (inf_le_left.trans (le_sup_right.trans free'))
  simpa only [LinearMap.flip_apply] using LinearMap.mem_ker.mp (sub h)

theorem centralA (A : ReadyA D j z) (hj : 0 < j) (_ha : 2 ≤ a) (_hd : 2 ≤ d)
    {L : Slot a d} (hL : L ∈ center D) :
    M D (wz a d * tail j 0 z * rev L) = 0 := by
  have he : rev L ∈ spanOf (testA a d j 0) := by
    apply rev_span
    refine (show center D ≤ _ from sup_le (sup_le (lift_span ?_) (inf_le_left.trans
      (lift_span ?_))) (inf_le_left.trans (lift_span ?_))) hL
    all_goals simp only [testA,Powers.flip,core,fringeA,fringeB]; intros; omega
  have hc : A.e 0 + z 0 ∈ BSpace a d :=
    lift_span (P:=deltaA a d) (Q:=fringeB a d) (by unfold deltaA fringeB; intros; omega) A.correction
  rw [← tail_delta A.same,mul_add,add_mul,map_add,mono_test (A.tests 0 (Nat.zero_le _)) he,
    zero_add,via,left_fringe hc hL]

theorem centralB (B : ReadyB D j z) (hj : 0 < j) (_ha : 2 ≤ a) (_hd : 2 ≤ d)
    {L : Slot a d} (hL : L ∈ center D) :
    M D (wz a d * L * tail j 0 z) = 0 := by
  have he : L ∈ spanOf (testB a d j 0) := by
    refine (show center D ≤ _ from sup_le (sup_le (lift_span ?_) (inf_le_left.trans
      (lift_span ?_))) (inf_le_left.trans (lift_span ?_))) hL
    all_goals simp only [testB,core,fringeA,fringeB]; intros; omega
  have hc : rev (B.e 0 + z 0) ∈ ASpace a d := by
    apply rev_span
    refine lift_span (P:=deltaB a d) ?_ B.correction
    simp only [deltaB,fringeA,Powers.flip]; intros; omega
  rw [← tail_delta B.same,mul_add,map_add,mul_right_comm (wz a d) L (tail j 0 B.e),
    mono_test (B.tests 0 (Nat.zero_le _)) he,zero_add]
  exact (via D L (rev (B.e 0 + z 0))).trans (right_fringe hL hc)

end
end Harborth.EvenGrid.Positive
end

/-! ### MixExtend -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path

variable {k : ℕ} {D : B1 a d} {z z' : ℕ → Slot a d}

def extendA (A : ReadyA D j z) : Prop :=
  ∃ U : ℕ → Slot a d, U 0 = Special.xi a d * tail j 0 A.e ∧
    (∀ n L, L ∈ spanOf (box a d j) → (∀ p q r, L q p q r = 0) → M D (U n * L) = 0) ∧
    (∀ n, U (n+1) + V a d * U n ∈ spanOf (boxB a d 1)) ∧
    (∀ n p q t, (U (n+1) + V a d * U n) q p t p = 0)

end
end Harborth.EvenGrid.Positive
end

/-! ### Mix -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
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

lemma xi_corr (hk : 0 < k) {J : Slot a d} (h : J ∈ spanOf (EvenGrid.Positive.deltaA a d)) :
    Special.xi a d * J ∈ spanOf (boxB a d k) := by
  induction h using Submodule.span_induction with
  | mem X h =>
    obtain ⟨e,he,rfl⟩ := h
    have eq : Special.xi a d * mono e =
        mono ⟨e.u,e.s+1,e.v,e.y⟩ + mono ⟨e.u,e.s,e.v,e.y+1⟩ := by
      funext i p q r;simp only [Special.xi,mono,Pi.mul_apply,Pi.add_apply,pow_succ];ring
    rw [eq]
    unfold EvenGrid.Positive.deltaA at he
    apply Submodule.add_mem <;> apply mon_mem <;> simp only [boxB] <;> omega
  | zero => simp
  | add _ _ _ _ i k => rw [mul_add];exact Submodule.add_mem _ i k
  | smul _ _ _ i => rw [mul_smul_comm];exact Submodule.smul_mem _ _ i

lemma corrections {A B : Slot a d} (ha : A ∈ spanOf (EvenGrid.Positive.deltaA a d))
    (hb : B ∈ spanOf (EvenGrid.Positive.deltaB a d)) :
    M D (wz a d * A * B) = 0 := by
  refine bilinear _ ?_ ha hb
  intro e he f hf
  rw [four_terms]
  unfold EvenGrid.Positive.deltaA at he
  unfold EvenGrid.Positive.deltaB at hf
  have t (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) : M D (mono (shiftP e f i j)) = 0 := by
    apply free; simp only [short,shiftP]; omega
  simp only [map_add,t 0 0 (by decide) (by decide), t 0 1 (by decide) (by decide),
    t 1 0 (by decide) (by decide),t 1 1 (by decide) (by decide),add_zero]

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

end Mix

theorem mixed_zero (A : ReadyA D j z) (B : ReadyB D k z') (hj : 0 < j) (hk : 0 < k)
    (_ha : 2 ≤ a) (_hd : 2 ≤ d) (_sa : ∀ i, i ≤ j → z i ∈ spanOf (ShapeA a d j i))
    (sb : ∀ i, i ≤ k → z' i ∈ spanOf (ShapeB a d k i)) (hA : extendA A) :
    M D (wz a d * tail j 0 z * tail k 0 z') = 0 := by
  have ha : tail j 0 A.e + tail j 0 z ∈ spanOf (EvenGrid.Positive.deltaA a d) := by
    rw [Mix.change_zero _ _ A.same]
    exact A.correction
  have hb : tail k 0 B.e + tail k 0 z' ∈ spanOf (EvenGrid.Positive.deltaB a d) := by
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

end
end Harborth.EvenGrid.Positive
end

/-! ### ProductFree -/
section
namespace Harborth.EvenGrid.Positive
open Common Common.Ordered Common.Path Finset Special
noncomputable section
variable {a d j k i : ℕ} {D : B1 a d} {z w : ℕ → Slot a d}
set_option maxHeartbeats 1200000

open Grid
def trimmed (a d : ℕ) (e : Powers) := e.y+2 ≤ a ∧ e.v+2 ≤ d

theorem rev_trim {P : ℕ → Powers → Prop} (hz : ∀ i, i ≤ j → z i ∈ spanOf (P i))
    (low : ∀ i, i ≤ j → ∀ g, P i g → g.s+2 ≤ a ∧ g.u+2 ≤ d) :
    rev (tail j 0 z) ∈ spanOf (trimmed a d) := by
  change flipMap a d (tail j 0 z) ∈ _
  simp only [tail,Nat.sub_zero,zero_add,map_sum]
  apply Submodule.sum_mem
  intro i hi
  have h : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
  have e := hz i h
  generalize z i = E at e ⊢
  induction e using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g,hg,rfl⟩ := hf
    rw [V_power]
    change rev (mono _) ∈ _
    rw [rev_mono]
    exact mon_mem _ (low i h g hg)
  | zero => simp
  | add _ _ _ _ x y => rw [mul_add,map_add];exact Submodule.add_mem _ x y
  | smul c _ _ x => rw [mul_smul_comm,map_smul];exact Submodule.smul_mem _ _ x

theorem center_trim {L : Slot a d} (hl : L ∈ center D) :
    L ∈ spanOf (fun g => g.y < a ∧ g.v < d) ∧
    rev L ∈ spanOf (fun g => g.y < a ∧ g.v < d) := by
  have h := center_band D hl
  constructor
  · exact lift_span (by simp only [band]; intros;omega) h
  · apply rev_span
    exact lift_span (by simp only [band,Powers.flip]; intros;omega) h

theorem lift_sum (F : Full D) (x : Tails D) :
    F.toLiftFamily.lift x =
      ∑ j : Level a d, (tail j.val 0 (fun i => F.eA j i (x j).1) +
        rev (tail j.val 0 (fun i => F.eB j i (x j).2))) := by
  rw [LiftFamily.lift_apply]
  apply sum_congr rfl
  intro j _
  simp only [tail,Nat.sub_zero,zero_add,sum_add_distrib]
  exact congrArg (_ + ·) (map_sum (flipMap a d) _ _).symm

end
end Harborth.EvenGrid.Positive
end

/-! ### ProductTests -/
section
namespace Harborth.EvenGrid.Positive
open Common Common.Ordered Common.Path Finset Special
noncomputable section
variable {a d j k i : ℕ} {D : B1 a d} {z w : ℕ → Slot a d}
set_option maxHeartbeats 1200000

open Grid
variable (F : Full D) (ha : 2 ≤ a) (hd : 2 ≤ d)

theorem trimA (j : Level a d) (x : ↥(limA D j.val)) :
    rev (tail j.val 0 (fun i => F.eA j i x)) ∈ spanOf (trimmed a d) := by
  have h := (mem_Icc.mp j.property).1
  refine rev_trim (fun i hi => F.shapeA j i hi x) ?_
  unfold ShapeA; intros; omega

theorem trimB (j : Level a d) (x : ↥(limB D j.val)) :
    rev (tail j.val 0 (fun i => F.eB j i x)) ∈ spanOf (trimmed a d) := by
  have h := (mem_Icc.mp j.property).1
  refine rev_trim (fun i hi => F.shapeB j i hi x) ?_
  unfold ShapeB; intros; omega

private theorem zero_pair {u v : K a d} (hu : u = 0) (hv : v = 0) : u+v = 0 := by rw [hu,hv,zero_add]
include ha hd in
theorem tests (extA : ∀ j x, extendA (F.readyA j x)) :
    ∀ J ∈ center D ⊔ LinearMap.range F.toLiftFamily.lift,
    ∀ L ∈ center D ⊔ LinearMap.range F.toLiftFamily.lift, form D J L = 0 := by
  intro J hJ L hL
  obtain ⟨p,hp,_,⟨x,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hJ
  obtain ⟨q,hq,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hL
  rw [map_add (form D),LinearMap.add_apply,map_add,map_add,center_tests hp hq,zero_add]
  rw [lift_sum F x,lift_sum F y]
  refine zero_pair ?_ (zero_pair ?_ ?_)
  · rw [map_sum];apply sum_eq_zero;intro k _
    rw [map_add,← via,← via]
    refine zero_pair ?_ (centralB (F.readyB k _) (mem_Icc.mp k.property).1 ha hd hp)
    refine short_product (center_trim hp).1 (trimA F k _) ?_
    unfold trimmed; intros; omega
  · rw [map_sum,LinearMap.sum_apply];apply sum_eq_zero;intro j _
    rw [map_add (form D),LinearMap.add_apply,← via,← via]
    refine zero_pair (centralA (F.readyA j _) (mem_Icc.mp j.property).1 ha hd hq) ?_
    refine short_product (trimB F j _) (center_trim hq).2 ?_
    unfold trimmed; intros; omega
  · rw [map_sum (form D),LinearMap.sum_apply];apply sum_eq_zero;intro j _
    rw [map_sum];apply sum_eq_zero;intro k _
    have hj := (mem_Icc.mp j.property).1
    have hk := (mem_Icc.mp k.property).1
    rw [map_add (form D),LinearMap.add_apply,map_add,map_add,← via,← via,← via,← via]
    simp only [show ∀ L : Slot a d, rev (rev L) = L from fun _ => rfl]
    refine zero_pair (zero_pair ?_ ?_) (zero_pair ?_ ?_)
    · exact selfA (F.readyA j (x j).1) (fun i h => F.shapeA j i h (x j).1) hk (fun i h => F.shapeA k i h (y k).1)
    · exact mixed_zero (F.readyA j (x j).1) (F.readyB k (y k).2) hj hk ha hd
        (fun i h => F.shapeA j i h (x j).1) (fun i h => F.shapeB k i h (y k).2) (extA j (x j).1)
    · refine short_product (trimB F j _) (trimA F k _) ?_
      unfold trimmed; intros; omega
    · rw [mul_right_comm]
      exact selfB (F.readyB k (y k).2) (fun i h => F.shapeB k i h (y k).2) hj (fun i h => F.shapeB j i h (x j).2)

end
end Harborth.EvenGrid.Positive
end
