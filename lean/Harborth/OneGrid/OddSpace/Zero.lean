import Mathlib.Combinatorics.Nullstellensatz
import Harborth.OneGrid.OddSpace.LiftFrac
import Harborth.OneGrid.Systems.Mask
import Harborth.OddGrid.TransferDivide
import Harborth.OddGrid.Residue

/-!
# One grid: the first space for an odd grid: Zero
Paper: Section `sec:W1`, Proposition `prop:W1`.
Parts: Correction, ZeroFold, ZeroPick, ZeroTests, ZeroDivide, ZeroMix, ZeroDim, ZeroJoint, ZeroMap,
ZeroCount, ZeroVanish, ZeroFinal, ZeroComplete. Last result: `level_zero`.
-/

/-! ### Correction -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 1200000

def plus (S T : Tail a b) : Tail a b where
  e i := S.e i + T.e i
  r i := S.r i + T.r i
  recurs i := by rw [S.recurs i,T.recurs i]; ring
  finite := by
    obtain ⟨n,h⟩ := S.finite
    obtain ⟨m,k⟩ := T.finite
    exact ⟨n+m,fun i hi => by rw [h i (by omega),k i (by omega),zero_add]⟩

def scaleTail (c : K a b) (T : Tail a b) : Tail a b where
  e i := c • T.e i
  r i := c • T.r i
  recurs i := by rw [T.recurs i,smul_add,mul_smul_comm]
  finite := by
    obtain ⟨n,h⟩ := T.finite
    exact ⟨n,fun i hi => by rw [h i hi,smul_zero]⟩

theorem separate_head (f : Poly a b) (P : Pred) :
    ∃ d ∈ span a b P, f+d ∈ span a b (fun x y s t => ¬P x y s t) := by
  have hf : f ∈ span a b (fun _ _ _ _ => True) := span_all _
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨x,y,s,t,_,rfl⟩ := h
    by_cases h : P x y s t
    · exact ⟨_,Submodule.neg_mem _ (mono_mem h),by simp⟩
    exact ⟨0,Submodule.zero_mem _,by rw [add_zero]; exact mono_mem h⟩
  | zero => exact ⟨0,by simp⟩
  | add f g _ _ ih ik =>
    obtain ⟨d,hd,ed⟩ := ih
    obtain ⟨c,hc,ec⟩ := ik
    exact ⟨_,Submodule.add_mem _ hd hc,by rw [add_add_add_comm];exact Submodule.add_mem _ ed ec⟩
  | smul c f _ ih =>
    obtain ⟨d,hd,ed⟩ := ih
    exact ⟨_,Submodule.smul_mem _ c hd,by rw [← smul_add];exact Submodule.smul_mem _ c ed⟩

def cutPosA (a b : ℕ) : Pred := fun x y s t => x=a ∧ y<b ∧ s+1=a ∧ t<b
def deltaA (a b : ℕ) (T : Tail a b) := (separate_head (T.e 0) (cutPosA a b)).choose
def fixA (a b : ℕ) (T : Tail a b) := addHead T (deltaA a b T)
theorem fixA_e (T : Tail a b) (i : ℕ) (hi : 0 < i) : (fixA a b T).e i = T.e i := by
  simp [fixA,addHead,hi.ne']
theorem fixA_high (T : Tail a b) (i : ℕ) (hi : 0 < i) : (fixA a b T).r i = T.r i := by
  simp [fixA,addHead,hi.ne']
theorem deltaA_mem (T : Tail a b) : deltaA a b T ∈ span a b (cutPosA a b) :=
  (separate_head (T.e 0) (cutPosA a b)).choose_spec.1

inductive GenA (G : B1 a b 1) (A : Submodule (K a b) (Poly a b)) : Tail a b → Prop
  | nil : GenA G A (nilTail a b)
  | head {p} (hp : p ∈ A) : GenA G A (addHead (nilTail a b) p)
  | center {p} (hp : p ∈ central a b) : GenA G A (addHead (nilTail a b) p)
  | pos {j T} (hj : 1 ≤ j) (h : PosA G j T) : GenA G A (fixA a b T)
  | add {S T} (hs : GenA G A S) (ht : GenA G A T) : GenA G A (plus S T)
  | scale (c : K a b) {T} (ht : GenA G A T) : GenA G A (scaleTail c T)

def cutPosB (a b : ℕ) : Pred := fun x y s t => y=b ∧ x<a ∧ t+1=b ∧ s<a
def deltaB (a b : ℕ) (T : Tail a b) := (separate_head (T.e 0) (cutPosB a b)).choose
def fixB (a b : ℕ) (T : Tail a b) := addHead T (deltaB a b T)
theorem fixB_e (T : Tail a b) (i : ℕ) (hi : 0 < i) : (fixB a b T).e i = T.e i := by
  simp [fixB,addHead,hi.ne']
theorem fixB_high (T : Tail a b) (i : ℕ) (hi : 0 < i) : (fixB a b T).r i = T.r i := by
  simp [fixB,addHead,hi.ne']
theorem deltaB_mem (T : Tail a b) : deltaB a b T ∈ span a b (cutPosB a b) :=
  (separate_head (T.e 0) (cutPosB a b)).choose_spec.1

inductive GenB (G : B1 a b 1) (B : Submodule (K a b) (Poly a b)) : Tail a b → Prop
  | nil : GenB G B (nilTail a b)
  | head {p} (hp : p ∈ B) : GenB G B (addHead (nilTail a b) p)
  
  | pos {j T} (hj : 1 ≤ j) (h : PosB G j T) : GenB G B (fixB a b T)
  | add {S T} (hs : GenB G B S) (ht : GenB G B T) : GenB G B (plus S T)
  | scale (c : K a b) {T} (ht : GenB G B T) : GenB G B (scaleTail c T)

end
end Harborth.OddGrid.Slot.Lim
end

/-! ### ZeroFold -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Module
open Harborth.Common (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)

def leftK : Kernel a b := fun p q => mask G 0 p.1 p.2 (.inl q.1)
def rightK : Kernel a b := fun p q => mask G 0 p.1 p.2 (.inr q.2)

theorem splitM (f : Poly a b) : M G f = fold (leftK G) f + fold (rightK G) f :=
  fold_add _ _ _

def cutA : Poly a b →ₗ[K a b] K a b :=
  ∑ p : O a, ∑ q : O b, ∑ s : O a, (weight x p * weight y q * weight x s *
    mask G 0 p q (.inl s)) • atPair (p,q) (s,q)

theorem cutA_test (P : Poly a b) (e g h : ℕ) :
    cutA G (P * mono e g h 0) = atA G P e g h := by
  simp only [cutA,atA,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp [atPair,mono]; ring

def cutB : Poly a b →ₗ[K a b] K a b :=
  ∑ p : O a, ∑ q : O b, ∑ s : O b, (weight x p * weight y q * weight y s *
    mask G 0 p q (.inr s)) • atPair (p,q) (p,s)

theorem cutB_test (P : Poly a b) (e g h : ℕ) :
    cutB G (P * mono e g 0 h) = atB G P e g h := by
  simp only [cutB,atB,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp [atPair,mono]; ring

theorem left_top (i j k : ℕ) :
    fold (leftK G) (mono i j k (2*b)) = cutA G (mono i j k 0) := by
  simp only [fold_apply,Fintype.sum_prod_type,cutA,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,at_mono,pow_zero,mul_one]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  
  refine sum_congr rfl fun s _ => ?_
  have w := Common.power (yin (a:=a) (h:=b)) (2*b) (by simp [O])
  simp only [O,Fintype.card_fin,if_true] at w
  conv => rhs; rw [← mul_one (_ * _), ← w, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [wt,leftK]
  ring

theorem right_top (i j k : ℕ) :
    fold (rightK G) (mono i j (2*a) k) = cutB G (mono i j 0 k) := by
  simp only [fold_apply,Fintype.sum_prod_type,cutB,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,at_mono,pow_zero,mul_one]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have w := Common.power (xin (a:=a) (h:=b)) (2*a) (by simp [O])
  simp only [O,Fintype.card_fin,if_true] at w
  conv => rhs; rw [← mul_one (_ * _), ← w, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [wt,rightK]
  ring

end
end Harborth.OddGrid.Slot.Lim
end

/-! ### ZeroPick -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Module
open Harborth.Common (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)
theorem cutA_strip {P : Poly a b}
    (hp : P ∈ span a b (fun _ _ s t => t = 0)) :
    fold (leftK G) (P * mono 0 0 0 (2*b)) = cutA G P := by
  induction hp using Submodule.span_induction with
  | mem f m =>
    obtain ⟨i,j,k,l,hl,rfl⟩ := m
    change l = 0 at hl
    subst l
    rw [mono_mul]
    simpa using left_top G i j k
  | zero => simp
  | add _ _ _ _ u v => rw [add_mul,map_add,u,v,map_add]
  | smul c _ _ u => rw [smul_mul_assoc,map_smul,u,map_smul]

theorem cutA_free {P : Poly a b}
    (hp : P ∈ span a b (fun _ _ s t => t < 2*b)) :
    fold (leftK G) P = 0 :=
  fold_span hp fun _ _ _ _ h => freeT _ h (by intros; rfl)

theorem cutA_pick {P : Poly a b}
    (hp : P ∈ span a b (fun _ _ s t => t = 0)) {n : ℕ} (hn : n < 2*b) :
    fold (leftK G) (eta * P * mono 0 0 0 n) =
      if n+1=2*b then cutA G P else 0 := by
  have eq : (eta : Poly a b) = mono 0 1 0 0 + mono 0 0 0 1 := by simp [eta,mono]
  rw [eq,add_mul,add_mul,map_add]
  have aux (i j s t : ℕ) (h : t+n < 2*b) :
      fold (leftK G) (mono i j s t * P * mono 0 0 0 n) = 0 := by
    rw [mul_comm _ P,mul_assoc,mono_mul]
    apply cutA_free
    exact span_mul hp (mono_mem (P:=fun _ _ s t => t < 2*b) h)
      (by intros; omega)
  rw [aux _ _ _ _ (by omega),zero_add]
  split
  · rename_i e
    rw [mul_comm _ P,mul_assoc,mono_mul,show 1+n = 2*b by omega]
    exact cutA_strip G hp
  · exact aux _ _ _ _ (by omega)

theorem cutB_strip {P : Poly a b}
    (hp : P ∈ span a b (fun _ _ s t => s = 0)) :
    fold (rightK G) (P * mono 0 0 (2*a) 0) = cutB G P := by
  induction hp using Submodule.span_induction with
  | mem f m =>
    obtain ⟨i,j,l,k,hl,rfl⟩ := m
    change l = 0 at hl
    subst l
    rw [mono_mul]
    simpa using right_top G i j k
  | zero => simp
  | add _ _ _ _ u v => rw [add_mul,map_add,u,v,map_add]
  | smul c _ _ u => rw [smul_mul_assoc,map_smul,u,map_smul]

theorem cutB_free {P : Poly a b}
    (hp : P ∈ span a b (fun _ _ s t => s < 2*a)) :
    fold (rightK G) P = 0 :=
  fold_span hp fun _ _ _ _ h => freeS _ h (by intros; rfl)

theorem cutB_pick {P : Poly a b}
    (hp : P ∈ span a b (fun _ _ s t => s = 0)) {n : ℕ} (hn : n < 2*a) :
    fold (rightK G) (xi * P * mono 0 0 n 0) =
      if n+1=2*a then cutB G P else 0 := by
  have eq : (xi : Poly a b) = mono 1 0 0 0 + mono 0 0 1 0 := by simp [xi,mono]
  rw [eq,add_mul,add_mul,map_add]
  have aux (i j s t : ℕ) (h : s+n < 2*a) :
      fold (rightK G) (mono i j s t * P * mono 0 0 n 0) = 0 := by
    rw [mul_comm _ P,mul_assoc,mono_mul]
    apply cutB_free
    exact span_mul hp (mono_mem (P:=fun _ _ s t => s < 2*a) h)
      (by intros; omega)
  rw [aux _ _ _ _ (by omega),zero_add]
  split
  · rename_i e
    rw [mul_comm _ P,mul_assoc,mono_mul,show 1+n = 2*a by omega]
    exact cutB_strip G hp
  · exact aux _ _ _ _ (by omega)

end
end Harborth.OddGrid.Slot.Lim
end

/-! ### ZeroTests -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Module
open Harborth.Common (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)
def smallA (a b : ℕ) := span a b (fun i j s t => i < a ∧ j < b ∧ s < a ∧ t = 0)
def smallB (a b : ℕ) := span a b (fun i j s t => i < a ∧ j < b ∧ s = 0 ∧ t < b)
def broad (a b : ℕ) := span a b (fun i j s t => i < a ∧ j ≤ b ∧ s < a ∧ t = 0)

theorem xi_mem : (xi : Poly a b) ∈ span a b (fun _ _ s t => s ≤ 1 ∧ t = 0) := by
  rw [show (xi : Poly a b) = mono 1 0 0 0 + mono 0 0 1 0 by simp [xi,mono]]
  exact Submodule.add_mem _ (mono_mem (by decide)) (mono_mem (by decide))

theorem eta_mem : (eta : Poly a b) ∈ span a b (fun _ _ s t => t ≤ 1 ∧ s = 0) := by
  rw [show (eta : Poly a b) = mono 0 1 0 0 + mono 0 0 0 1 by simp [eta,mono]]
  exact Submodule.add_mem _ (mono_mem (by decide)) (mono_mem (by decide))

theorem test_left {P : Poly a b} (hp : P ∈ smallA a b) {i j s t : ℕ} (hs : s<a) (ht : t<b) :
    M G (wz * (mono 0 0 0 b * P) * mono i j s t) =
      if t+1=b then atA G (xi*P) i j s else 0 := by
  unfold smallA at hp
  have aux : xi * P * mono i j s 0 ∈ span a b (fun _ _ _ t => t = 0) :=
    span_mul (span_mul (R:=fun _ _ _ t => t=0) xi_mem hp (by intros; omega))
      (mono_mem (P:=fun _ _ _ t => t=0) rfl) (by intros; omega)
  rw [splitM]
  have eq : wz * (mono 0 0 0 b * P) * mono i j s t =
      eta * (xi * P * mono i j s 0) * mono 0 0 0 (b+t) := by
    change xi * eta * _ * _ = _
    simp only [mono,pow_add,pow_zero]; ring
  rw [eq,cutA_pick G aux (by omega),cutA_test]; simp only [show (b+t+1=2*b) ↔ (t+1=b) by omega]
  rw [← eq,cutB_free,add_zero]
  change xi * eta * _ * _ ∈ _
  exact span_mul (span_mul (R:=fun _ _ s _ => s≤a)
    (span_mul (R:=fun _ _ s _ => s≤1) xi_mem eta_mem (by intros; omega))
    (span_mul (R:=fun _ _ s _ => s<a) (mono_mem (P:=fun _ _ s _ => s=0) rfl) hp
      (by intros; omega)) (by intros; omega))
    (mono_mem (P:=fun _ _ s _ => s<a) hs) (by intros; omega)

theorem test_right {P : Poly a b} (hp : P ∈ smallB a b) {i j s t : ℕ} (hs : s<a) (ht : t<b) :
    M G (wz * (mono 0 0 a 0 * P) * mono i j s t) =
      if s+1=a then atB G (eta*P) i j t else 0 := by
  unfold smallB at hp
  have aux : eta * P * mono i j 0 t ∈ span a b (fun _ _ s _ => s = 0) :=
    span_mul (span_mul (R:=fun _ _ s _ => s=0) eta_mem hp (by intros; omega))
      (mono_mem (P:=fun _ _ s _ => s=0) rfl) (by intros; omega)
  rw [splitM]
  have eq : wz * (mono 0 0 a 0 * P) * mono i j s t =
      xi * (eta * P * mono i j 0 t) * mono 0 0 (a+s) 0 := by
    change xi * eta * _ * _ = _
    simp only [mono,pow_add,pow_zero]; ring
  rw [eq,cutB_pick G aux (by omega),cutB_test]; simp only [show (a+s+1=2*a) ↔ (s+1=a) by omega]
  rw [← eq,cutA_free,zero_add]
  change xi * eta * _ * _ ∈ _
  exact span_mul (span_mul (R:=fun _ _ _ t => t≤b)
    (span_mul (R:=fun _ _ _ t => t≤1) xi_mem eta_mem (by intros; omega))
    (span_mul (R:=fun _ _ _ t => t<b) (mono_mem (P:=fun _ _ _ t => t=0) rfl) hp
      (by intros; omega)) (by intros; omega))
    (mono_mem (P:=fun _ _ _ t => t<b) ht) (by intros; omega)

end
end Harborth.OddGrid.Slot.Lim
end

/-! ### ZeroDivide -/
section
namespace Harborth.OddGrid.Slot.Lim
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 900000

def top : Poly a b →ₗ[K a b] Poly a b :=
  onMono fun i j s t => if t+1 = b then mono i j s 0 else 0

theorem top_mono (i j s t : ℕ) :
    top (mono i j s t : Poly a b) = if t+1 = b then mono i j s 0 else 0 :=
  onMono_apply _ _ _ _ _

private def edgeCoeff : Poly a b →ₗ[K a b] Poly a b :=
  onMono fun i j s t => if t = b then mono i j s 0 else 0

private theorem edge_eta (P : Poly a b)
    (hp : P ∈ span a b (fun i j s t => i < a ∧ j < b ∧ s = 0 ∧ t < b)) :
    edgeCoeff (eta * P) = top P := by
  induction hp using Submodule.span_induction with
  | mem f m =>
    obtain ⟨i,j,s,t,h,rfl⟩ := m
    rw [show (eta : Poly a b) = mono 0 1 0 0 + mono 0 0 0 1 by simp [eta,mono],add_mul]
    simp [mono_mul,edgeCoeff,onMono_apply,top_mono,ne_of_lt h.2.2.2,Nat.add_comm 1 t]
  | zero => simp
  | add _ _ _ _ i j => rw [mul_add,map_add,i,j,map_add]
  | smul c _ _ i => rw [mul_smul_comm,map_smul,i,map_smul]

theorem wide_trim (f : Vec0 a b) (P : Poly a b)
    (hp : P ∈ span a b (fun i j s t => i < a ∧ j < b ∧ s = 0 ∧ t < b))
    (he : lead0 f = eta * P) :
    wide0 f + mono 0 0 a 0 * top P ∈
      span a b (fun i j s t => i < a ∧ j ≤ b ∧ s < a ∧ t = 0) := by
  rw [← edge_eta P hp,← he,wide0,lead0,map_sum,mul_sum,← sum_add_distrib]
  apply Submodule.sum_mem
  intro i _
  rcases lt_trichotomy i.2.2.val b with l|e|g
  · simp [not_le.mpr l,l.le,edgeCoeff,onMono_apply,l.ne]
  · simp [e,edgeCoeff,onMono_apply,mono_mul,CharTwo.add_self_eq_zero]
  · simp only [if_pos g.le,if_neg (not_le.mpr g),map_zero,mul_zero,add_zero]
    exact Submodule.smul_mem _ _ (mono_mem ⟨i.1.isLt,Nat.le_of_lt_succ i.2.1.isLt,by omega,rfl⟩)

private def leadShape (a b : ℕ) : Pred :=
  fun i j s t => i < a ∧ j ≤ b ∧ s = 0 ∧ t ≤ b

private theorem lead_mem (f : Vec0 a b) : lead0 f ∈ span a b (leadShape a b) := by
  apply Submodule.sum_mem
  intro i _
  split
  · exact Submodule.smul_mem _ _ (mono_mem ⟨i.1.isLt,Nat.le_of_lt_succ i.2.1.isLt,rfl,by assumption⟩)
  exact Submodule.zero_mem _

private theorem diag_mono0 (i j t : ℕ) :
    diag (mono i j 0 t : Poly a b) = mono i (j+t) 0 0 := by
  simp [mono,diag,rename_X,pow_add,mul_assoc]

private theorem diag_zero (f : Poly a b) (hf : f ∈ span a b (leadShape a b))
    (hz : ∀ p q, atPair (p,q) (p,q) f = 0) : diag f = 0 := by
  classical
  have h : diag f ∈ span a b (fun i j s t => i ≤ 2*a ∧ j ≤ 2*b ∧ s = 0 ∧ t = 0) := by
    apply span_map (rename ![0,1,0,1]).toLinearMap hf
    rintro i j s t ⟨h₁,h₂,rfl,h₄⟩
    change diag (mono i j 0 t) ∈ _
    rw [diag_mono0]
    exact mono_mem ⟨by omega,by omega,rfl,rfl⟩
  let S : Fin 4 → Finset (K a b) := ![univ.image x,univ.image y,{0},{0}]
  apply eq_zero_of_eval_zero_at_prod_finset _ S
  · have bound : ∀ i : Fin 4, degreeOf i (diag f) ≤ ![2*a,2*b,0,0] i := by
      intro i
      apply degreeOf_le_iff.mpr
      intro m hm
      obtain ⟨u,v,w,z⟩ := span_iff.mp h m hm
      fin_cases i <;> simp [u,v,w,z]
    intro i
    apply lt_of_le_of_lt (bound i)
    fin_cases i <;> simp [S,card_image_of_injective _ xin,card_image_of_injective _ yin,O]
  · intro z hz'
    obtain ⟨p,_,hp⟩ := mem_image.mp (show z 0 ∈ univ.image x from hz' 0)
    obtain ⟨q,_,hq⟩ := mem_image.mp (show z 1 ∈ univ.image y from hz' 1)
    have e : z ∘ ![0,1,0,1] = ![x p,y q,x p,y q] := by
      funext i
      fin_cases i <;> simp [hp,hq]
    rw [diag,eval_rename,e,← aeval_eq_eval]
    exact hz p q

private theorem diag_dvd (f : Poly a b) (hf : f ∈ span a b (leadShape a b)) :
    eta ∣ f + diag f := by
  induction hf using Submodule.span_induction with
  | mem f m =>
    obtain ⟨i,j,s,t,⟨_,_,rfl,_⟩,rfl⟩ := m
    rw [diag_mono0]
    have h : eta ∣ (X 3 : Poly a b)^t + X 1^t := by
      rw [eta,add_comm (X 1),← CharTwo.sub_eq_add,← CharTwo.sub_eq_add]
      exact sub_dvd_pow_sub_pow _ _ _
    convert dvd_mul_of_dvd_right h (X 0 ^ i * X 1 ^ j) using 1
    simp [mono,pow_add,mul_add,mul_assoc]
  | zero => simp [diag]
  | add _ _ _ _ i j =>
    rw [diag,map_add,add_add_add_comm]
    exact dvd_add i j
  | smul c _ _ i =>
    rw [diag,map_smul,← smul_add,smul_eq_C_mul]
    exact dvd_mul_of_dvd_right i _

private theorem eta_degree (i : Fin 4) (h : i = 1 ∨ i = 3) :
    degreeOf i (eta : Poly a b) = 1 := by
  have aux (j : Fin 4) (hj : i ≠ j) :
      degreeOf i (X i + X j : Poly a b) = 1 := by
    have lt : degreeOf i (X j : Poly a b) < degreeOf i (X i : Poly a b) := by
      rw [degreeOf_X_of_ne (by grind),degreeOf_X_self]; decide
    rw [degreeOf_add_eq_of_degreeOf_lt lt,degreeOf_X_self]
  unfold eta
  rcases h with rfl|rfl
  · exact aux _ (by decide)
  rw [add_comm]
  exact aux _ (by decide)

theorem divide_lead (G : B1 a b 1) (h : ZeroTests G) (f : Vec0 a b) (hf : f ∈ limB G 0) :
    ∃ P ∈ span a b (fun i j s t => i < a ∧ j < b ∧ s = 0 ∧ t < b), lead0 f = eta * P := by
  have mem := lead_mem f
  have d := diag_dvd _ mem
  rw [OddGrid.Slot.Lim.diag_zero _ mem (h.diag f hf),add_zero] at d
  obtain ⟨P,e⟩ := d
  refine ⟨P,span_iff.mpr ?_,e⟩
  intro m hm
  have np : P ≠ 0 := by rintro rfl; simp at hm
  have ne : (eta : Poly a b) ≠ 0 := right_ne_zero_of_mul wz_ne
  rw [e] at mem
  obtain ⟨n,hn⟩ := support_nonempty.mpr (mul_ne_zero ne np)
  have ha := (span_iff.mp mem n hn).1
  have bound (i : Fin 4) (k : ℕ)
      (u : ∀ n : Fin 4 →₀ ℕ, leadShape a b (n 0) (n 1) (n 2) (n 3) → n i ≤ k) :
      degreeOf i (eta : Poly a b) + m i ≤ k := by
    have h' : degreeOf i (eta * P) ≤ k :=
      degreeOf_le_iff.mpr fun n hn => u n (span_iff.mp mem n hn)
    rw [degreeOf_mul_eq ne np] at h'
    exact le_trans (Nat.add_le_add_left (degreeOf_le_iff.mp le_rfl m hm) _) h'
  have x' := bound 0 (a-1) (fun _ h => Nat.le_sub_one_of_lt h.1)
  have y' := bound 1 b (fun _ h => h.2.1)
  have s' := bound 2 0 (fun _ h => h.2.2.1.le)
  have t' := bound 3 b (fun _ h => h.2.2.2)
  rw [eta_degree _ (Or.inl rfl)] at y'
  rw [eta_degree _ (Or.inr rfl)] at t'
  omega

end
end Harborth.OddGrid.Slot.Lim
end

/-! ### ZeroMix -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Module
open Harborth.Common (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)
theorem mix_left {P Q : Poly a b} (hp : P ∈ smallB a b) (hq : Q ∈ smallA a b) :
    fold (leftK G) (wz * (mono 0 0 0 b * Q) * (mono 0 0 a 0 * P)) =
      cutA G (xi * (mono 0 0 a 0 * top P) * Q) := by
  unfold smallA at hq
  unfold smallB at hp
  induction hp using Submodule.span_induction with
  | mem f m =>
    obtain ⟨i,j,k,l,h,rfl⟩ := m
    obtain ⟨hi,hj,rfl,hl⟩ := h
    have aux : xi * (mono 0 0 a 0 * mono i j 0 0) * Q ∈ span a b (fun _ _ _ t => t=0) := by
      rw [mono_mul]
      exact span_mul (span_mul (R:=fun _ _ _ t => t=0) xi_mem
        (mono_mem (P:=fun _ _ _ t => t=0) rfl) (by intros; omega)) hq (by intros; omega)
    have eq : wz * (mono 0 0 0 b * Q) * (mono 0 0 a 0 * mono i j 0 l) =
        eta * (xi * (mono 0 0 a 0 * mono i j 0 0) * Q) * mono 0 0 0 (b+l) := by
      change xi * eta * _ * _ = _
      simp only [mono,pow_add,pow_zero]; ring
    rw [eq,cutA_pick G aux (by omega),top_mono]
    split_ifs <;> first | rfl | omega | simp
  | zero => simp
  | add _ _ _ _ u v => simp only [map_add,mul_add,add_mul,u,v]
  | smul c _ _ u => simp only [map_smul,mul_smul_comm,smul_mul_assoc,u]

theorem mix_right (H : ZeroTests G) {f : Vec0 a b} (hf : f ∈ limB G 0)
    {P Q : Poly a b} (hp : P ∈ smallB a b) (hp' : lead0 f = eta * P) (hq : Q ∈ smallA a b) :
    fold (rightK G) (wz * (mono 0 0 0 b * Q) * (mono 0 0 a 0 * P)) +
      cutA G (xi * wide0 f * Q) = 0 := by
  unfold smallA at hq
  unfold smallB at hp
  induction hq using Submodule.span_induction with
  | mem q m =>
    obtain ⟨i,j,k,l,h,rfl⟩ := m
    obtain ⟨hi,hj,hk,rfl⟩ := h
    have aux : eta * P * mono i j 0 b ∈ span a b (fun _ _ s _ => s=0) :=
      span_mul (span_mul (R:=fun _ _ s _ => s=0) eta_mem hp (by intros; omega))
        (mono_mem (P:=fun _ _ s _ => s=0) rfl) (by intros; omega)
    have eq : wz * (mono 0 0 0 b * mono i j k 0) * (mono 0 0 a 0 * P) =
        xi * (eta * P * mono i j 0 b) * mono 0 0 (a+k) 0 := by
      change xi * eta * _ * _ = _
      simp only [mono,pow_add,pow_zero]; ring
    rw [eq,cutB_pick G aux (by omega),← hp',cutB_test,cutA_test]
    simp only [show a+k+1=2*a ↔ k+1=a by omega]
    exact H.high f hf i j k hi hj hk
  | zero => simp
  | add _ _ _ _ u v =>
    simp only [map_add,mul_add,add_mul]
    rw [add_add_add_comm,u,v,zero_add]
  | smul c _ _ u => simp only [map_smul,mul_smul_comm,smul_mul_assoc,← smul_add,u,smul_zero]

end
end Harborth.OddGrid.Slot.Lim
end

/-! ### ZeroDim -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Module
open Harborth.Common (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)

open MvPolynomial
def layer (a b m : ℕ) := span a b (fun i j s t => i < a ∧ j < m ∧ s < a ∧ t = 0)

theorem layer_dim (a b m : ℕ) : FiniteDimensional (K a b) (layer a b m) ∧
    finrank (K a b) (layer a b m) = a * (m * a) := by
  let I := Fin a × Fin m × Fin a
  let r : I → Fin 4 →₀ ℕ := fun p => expo p.1 p.2.1 p.2.2 0
  have inj : Function.Injective r := by
    rintro ⟨i,j,k⟩ ⟨x,y,z⟩ h
    have hi := DFunLike.congr_fun h 0
    have hj := DFunLike.congr_fun h 1
    have hk := DFunLike.congr_fun h 2
    simp [r,expo] at hi hj hk
    exact Prod.ext (Fin.ext hi) (Prod.ext (Fin.ext hj) (Fin.ext hk))
  let v := (basisMonomials (Fin 4) (K a b)) ∘ r
  have li := (basisMonomials (Fin 4) (K a b)).linearIndependent.comp r inj
  have eq : layer a b m = Submodule.span (K a b) (Set.range v) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,j,k,l,⟨hi,hj,hk,rfl⟩,rfl⟩
      apply Submodule.subset_span
      exact ⟨(⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩),by simp [v,r,coe_basisMonomials,mono_eq]⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,j,k⟩,rfl⟩
      simp only [v,r,Function.comp_apply,coe_basisMonomials,← mono_eq]
      exact mono_mem ⟨i.isLt,j.isLt,k.isLt,rfl⟩
  rw [eq]
  exact ⟨Module.Finite.span_of_finite _ (Set.finite_range v), (finrank_span_eq_card li).trans (by simp [I])⟩

instance finiteSmall (a b : ℕ) : FiniteDimensional (K a b) (smallA a b) :=
  (layer_dim a b b).1

theorem broad_eq (a b : ℕ) : broad a b = layer a b (b+1) := by
  unfold broad layer
  simp

instance finiteBroad (a b : ℕ) : FiniteDimensional (K a b) (broad a b) := by
  rw [broad_eq]
  exact (layer_dim a b _).1

end
end Harborth.OddGrid.Slot.Lim
end

/-! ### ZeroJoint -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Module
open Harborth.Common (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)
open MvPolynomial
open Harborth.Lists.OrderOne.Shift

def leadL (a b : ℕ) : Vec0 a b →ₗ[K a b] Poly a b where
  toFun := lead0
  map_add' := by
    intros
    simp only [lead0,Pi.add_apply,add_smul,← sum_add_distrib]
    apply sum_congr rfl; intros; split <;> simp
  map_smul' := by
    intros
    simp only [lead0,Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,smul_sum]
    apply sum_congr rfl; intros; split <;> simp [mul_smul]

theorem lead_coeff {f : Vec0 a b} (hf : lead0 f = 0) (i : Box a (b+1) (a+b+1))
    (hi : i.2.2.val ≤ b) : f i = 0 := by
  let r : Box a (b+1) (a+b+1) → Fin 4 →₀ ℕ :=
    fun p => expo p.1 p.2.1 0 p.2.2
  have inj : Function.Injective r := by
    rintro ⟨u,v,w⟩ ⟨x,y,z⟩ h
    have hx := DFunLike.congr_fun h 0
    have hy := DFunLike.congr_fun h 1
    have hz := DFunLike.congr_fun h 3
    simp [r,expo] at hx hy hz
    exact Prod.ext (Fin.ext hx) (Prod.ext (Fin.ext hy) (Fin.ext (by change w.val = z.val; omega)))
  have li := (basisMonomials (Fin 4) (K a b)).linearIndependent.comp r inj
  have eq := Fintype.linearIndependent_iff.mp li
    (fun j => if j.2.2.val ≤ b then f j else 0) (by
      simpa only [lead0,mono_eq,Function.comp_apply,coe_basisMonomials,r,ite_smul,zero_smul] using hf) i
  simpa only [if_pos hi] using eq

def wideL (a b : ℕ) : Vec0 a b →ₗ[K a b] Poly a b where
  toFun := wide0
  map_add' := by
    intros
    simp only [wide0,Pi.add_apply,add_smul,← sum_add_distrib]
    apply sum_congr rfl; intros; split <;> simp
  map_smul' := by
    intros
    simp only [wide0,Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,smul_sum]
    apply sum_congr rfl; intros; split <;> simp [mul_smul]

theorem wide_coeff {f : Vec0 a b} (hf : wide0 f = 0) (i : Box a (b+1) (a+b+1))
    (hi : b ≤ i.2.2.val) : f i = 0 := by
  let r : Box a (b+1) (a+b+1) → Fin 4 →₀ ℕ :=
    fun p => expo p.1 p.2.1 (a+b-p.2.2.val) 0
  have inj : Function.Injective r := by
    rintro ⟨u,v,w⟩ ⟨x,y,z⟩ h
    have hx := DFunLike.congr_fun h 0
    have hy := DFunLike.congr_fun h 1
    have hz := DFunLike.congr_fun h 2
    simp [r,expo] at hx hy hz
    exact Prod.ext (Fin.ext hx) (Prod.ext (Fin.ext hy) (Fin.ext (by change w.val = z.val; omega)))
  have li := (basisMonomials (Fin 4) (K a b)).linearIndependent.comp r inj
  have eq := Fintype.linearIndependent_iff.mp li
    (fun j => if b ≤ j.2.2.val then f j else 0) (by
      simpa only [wide0,mono_eq,Function.comp_apply,coe_basisMonomials,r,ite_smul,zero_smul] using hf) i
  simpa only [if_pos hi] using eq

theorem joint {f : Vec0 a b} (h : lead0 f = 0) (k : wide0 f = 0) : f = 0 := by
  funext i
  exact (le_total i.2.2.val b).elim (lead_coeff h i) (wide_coeff k i)
end
end Harborth.OddGrid.Slot.Lim
end

/-! ### ZeroMap -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Module
open Harborth.Common (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)

open LinearMap

def quotient (f : limB G 0) (H : ZeroTests G) := (divide_lead G H f f.property).choose
variable (H : ZeroTests G)
theorem qsmall (f : limB G 0) : quotient G f H ∈ smallB a b :=
  (divide_lead G H f f.property).choose_spec.1
theorem qeq (f : limB G 0) : leadL a b f.val = eta * quotient G f H :=
  (divide_lead G H f f.property).choose_spec.2

theorem eta_ne : (eta : Poly a b) ≠ 0 := by
  simp only [eta,ne_eq,CharTwo.add_eq_zero,MvPolynomial.X_inj]
  decide

def Qmap : limB G 0 →ₗ[K a b] Poly a b where
  toFun f := quotient G f H
  map_add' := by
    intro x y
    apply mul_left_cancel₀ eta_ne
    rw [mul_add,← qeq,← qeq,← qeq,Submodule.coe_add,map_add]
  map_smul' := by
    intro c f
    apply mul_left_cancel₀ eta_ne
    rw [RingHom.id_apply,mul_smul_comm,← qeq,← qeq,Submodule.coe_smul_of_tower,map_smul]

def pairA : smallA a b →ₗ[K a b] Dual (K a b) (broad a b) :=
  LinearMap.mk₂ _ (fun Q R => cutA G (xi * R.val * Q.val))
    (by intros; rw [Submodule.coe_add,mul_add,map_add])
    (by intros; rw [Submodule.coe_smul_of_tower,mul_smul_comm,map_smul])
    (by intros; rw [Submodule.coe_add,mul_add,add_mul,map_add])
    (by intros; rw [Submodule.coe_smul_of_tower,mul_smul_comm,smul_mul_assoc,map_smul])

theorem zero_wide (f : ker (Qmap G H)) : wide0 f.val.val ∈ broad a b := by
  have z : lead0 f.val.val = eta * 0 := by
    exact (qeq G H f.val).trans (congrArg (eta * ·) (mem_ker.mp f.property))
  simpa [broad] using wide_trim _ 0 (Submodule.zero_mem (smallB a b)) z

def kernelMap : ker (Qmap G H) →ₗ[K a b] broad a b :=
  (((wideL a b).domRestrict (limB G 0)).domRestrict (ker (Qmap G H))).codRestrict _
    (zero_wide G H)

theorem kernel_inj : Function.Injective (kernelMap G H) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f h
  apply Subtype.ext
  apply Subtype.ext
  apply joint
  · exact (qeq G H f.val).trans ((congrArg (eta * ·) (mem_ker.mp f.property)).trans (mul_zero _))
  · exact congrArg Subtype.val h

end
end Harborth.OddGrid.Slot.Lim
end

/-! ### ZeroCount -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Module
open Harborth.Common (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)
open LinearMap
variable (H : ZeroTests G)

theorem kernel_orthogonal (f : ker (Qmap G H)) (Q : smallA a b) :
    pairA G Q (kernelMap G H f) = 0 := by
  change cutA G (xi * wide0 f.val.val * Q.val) = 0
  have z : lead0 f.val.val = eta * 0 :=
    (qeq G H f.val).trans (congrArg (eta * ·) (mem_ker.mp f.property))
  simpa using mix_right G H f.val.property (Submodule.zero_mem (smallB a b)) z Q.property

theorem compare_dims {k U V W : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k U] [FiniteDimensional k V]
    (L : U →ₗ[k] Dual k V) (T : W →ₗ[k] V) (h : Function.Injective T)
    (orth : ∀ f Q, L Q (T f) = 0) :
    finrank k W + finrank k U ≤ finrank k V + finrank k (ker L) := by
  have sub : range T ≤ (range L).dualCoannihilator := by
    rintro _ ⟨f,rfl⟩
    apply (Submodule.mem_dualCoannihilator _).mpr
    rintro _ ⟨Q,rfl⟩
    exact orth f Q
  have u := Submodule.finrank_mono sub
  rw [finrank_range_of_inj h] at u
  have v := Subspace.finrank_add_finrank_dualCoannihilator_eq (range L)
  have s := L.finrank_range_add_finrank_ker
  omega

set_option maxHeartbeats 1200000 in
theorem zero_count :
    b0 G 0 ≤ (finrank (K a b) (ker (pairA G)) : ℤ) + finrank (K a b) (range (Qmap G H)) := by
  have u := compare_dims (k:=K a b) (U:=smallA a b) (V:=broad a b) (W:=ker (Qmap G H))
    (pairA G) (kernelMap G H) (kernel_inj G H) (kernel_orthogonal G H)
  have m := (Qmap G H).finrank_range_add_finrank_ker
  have sm : finrank (K a b) (smallA a b) = a*(b*a) := (layer_dim a b b).2
  have br : finrank (K a b) (broad a b) = a*((b+1)*a) := by
    rw [broad_eq]; exact (layer_dim a b _).2
  have q := dimB G 0
  rw [sm] at u
  rw [br,show a*((b+1)*a) = a*(b*a)+a^2 by ring] at u
  unfold b0
  rw [← Nat.cast_pow]
  omega

end
end Harborth.OddGrid.Slot.Lim
end

/-! ### ZeroVanish -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Module
open Harborth.Common (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)
open LinearMap
variable (H : ZeroTests G)
theorem exceptional (Q : ker (pairA G)) (f : limB G 0) :
    M G (wz * (mono 0 0 0 b * Q.val.val) * (mono 0 0 a 0 * quotient G f H)) = 0 := by
  have h := qeq G H f
  have r := mix_right G H f.property (qsmall G H f) h Q.val.property
  have t := wide_trim _ _ (qsmall G H f) h
  have k := LinearMap.congr_fun (mem_ker.mp Q.property) ⟨_,t⟩
  change cutA G (xi * (wide0 f.val + mono 0 0 a 0 * top (quotient G f H)) * Q.val.val) = 0 at k
  rw [mul_add,add_mul,map_add] at k
  rw [splitM,mix_left G (qsmall G H f) Q.val.property,← CharTwo.add_eq_zero.mp k,add_comm]
  exact r

theorem test_Q (Q : ker (pairA G)) {E : Poly a b} (he : E ∈ span a b (testA a b 0)) :
    M G (wz * (mono 0 0 0 b * Q.val.val) * E) = 0 := by
  induction he using Submodule.span_induction with
  | mem f m =>
    obtain ⟨i,j,s,t,h,rfl⟩ := m
    unfold testA at h
    rw [test_left G Q.val.property (by omega) (by omega)]
    split
    · rw [← cutA_test,show xi * Q.val.val * mono i j s 0 = xi * mono i j s 0 * Q.val.val by ring]
      exact LinearMap.congr_fun (mem_ker.mp Q.property)
        ⟨mono i j s 0,mono_mem (P:=fun i j s t => i < a ∧ j ≤ b ∧ s < a ∧ t = 0) (by omega)⟩
    · rfl
  | zero => simp
  | add _ _ _ _ u v => rw [mul_add,map_add,u,v,zero_add]
  | smul c _ _ u => rw [mul_smul_comm,map_smul,u,smul_zero]

theorem test_P (f : limB G 0) {E : Poly a b} (he : E ∈ span a b (testB a b 0)) :
    M G (wz * (mono 0 0 a 0 * quotient G f H) * E) = 0 := by
  induction he using Submodule.span_induction with
  | mem p m =>
    obtain ⟨i,j,s,t,h,rfl⟩ := m
    unfold testB at h
    rw [test_right G (qsmall G H f) (by omega) (by omega)]
    split
    · rw [← qeq]
      exact H.low f f.property i j t (by omega) (by omega) (by omega)
    · rfl
  | zero => simp
  | add _ _ _ _ u v => rw [mul_add,map_add,u,v,zero_add]
  | smul c _ _ u => rw [mul_smul_comm,map_smul,u,smul_zero]

end
end Harborth.OddGrid.Slot.Lim
end

/-! ### ZeroFinal -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Module
open Harborth.Common (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)
open LinearMap

def shiftA : ker (pairA G) →ₗ[K a b] Poly a b where
  toFun Q := mono 0 0 0 b * Q.val.val
  map_add' := by intros; simp [mul_add]
  map_smul' := by intros; simp

def shiftB (H : ZeroTests G) : range (Qmap G H) →ₗ[K a b] Poly a b where
  toFun P := mono 0 0 a 0 * P.val
  map_add' := by intros; simp [mul_add]
  map_smul' := by intros; simp

theorem mon_ne (i j s t : ℕ) : (mono i j s t : Poly a b) ≠ 0 := by
  rw [mono_eq]
  simp

theorem shiftA_inj : Function.Injective (shiftA G) := fun _ _ h =>
  Subtype.ext (Subtype.ext (mul_left_cancel₀ (mon_ne 0 0 0 b) h))

theorem shiftB_inj (H : ZeroTests G) : Function.Injective (shiftB G H) := fun _ _ h =>
  Subtype.ext (mul_left_cancel₀ (mon_ne 0 0 a 0) h)

private theorem finite_sub (k V : Type) [Field k] [AddCommGroup V] [Module k V]
    (h : FiniteDimensional k V) (U : Submodule k V) : Module.Finite k U := by infer_instance

set_option maxHeartbeats 900000 in
theorem zero_spaces_all (H : ZeroTests G) : ∃ A B, ZeroSpaces G A B := by
  have small : Module.Finite (K a b) (smallA a b) := finiteSmall a b
  have left : Module.Finite (K a b) (ker (pairA G)) := by
    exact (show ∀ U : Submodule (K a b) (smallA a b), Module.Finite (K a b) U from finite_sub _ _ (finiteSmall a b)) _
  refine ⟨range (shiftA G),range (shiftB G H),?_,inferInstance,inferInstance,?_,?_,?_,?_,?_⟩
  · rw [finrank_range_of_inj (shiftA_inj G),finrank_range_of_inj (shiftB_inj G H)]
    exact zero_count G H
  · rintro _ ⟨Q,rfl⟩
    exact span_mul (mono_mem (P:=fun i j s t => i=0 ∧ j=0 ∧ s=0 ∧ t=b)
      ⟨rfl,rfl,rfl,rfl⟩) Q.val.property (by intros; omega)
  · rintro _ ⟨⟨_,f,rfl⟩,rfl⟩
    exact span_mul (mono_mem (P:=fun i j s t => i=0 ∧ j=0 ∧ s=a ∧ t=0)
      ⟨rfl,rfl,rfl,rfl⟩) (qsmall G H f) (by intros; omega)
  · rintro _ ⟨Q,rfl⟩ _ h
    exact test_Q G Q h
  · rintro _ ⟨⟨_,f,rfl⟩,rfl⟩ _ h
    exact test_P G H f h
  · rintro _ ⟨Q,rfl⟩ _ ⟨⟨_,f,rfl⟩,rfl⟩
    exact exceptional G H Q f

end
end Harborth.OddGrid.Slot.Lim
end

/-! ### ZeroComplete -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Module
open Harborth.Common (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)

theorem level_zero : ∃ A B, ZeroSpaces G A B := zero_spaces_all G (zeroTests G)

end
end Harborth.OddGrid.Slot.Lim
end
