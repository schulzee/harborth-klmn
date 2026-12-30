import Harborth.OneGrid.SecondSpace.GridPos
import Harborth.Count.Pairs.Defs
import Harborth.OneGrid.OddSpace.Zero
import Harborth.OneGrid.OddSpace.LiftBuild
import Harborth.OneGrid.OddSpace.Tagged

/-!
# One grid: the second space: LiftStep
Paper: Section `sec:W2`, Proposition `prop:W2`.
Parts: GridShift, GridEdge, GridTests, GridPair, GridSystems, GridGrade, LiftGoal, LiftDual,
LiftPrim, LiftStep. Last result: `stepB`.
-/

/-! ### GridShift -/
section
namespace Harborth.OddPairs
open Finset Harborth.OddGrid Harborth.OddGrid.Slot
open Harborth.OddGrid.Slot.Lim (diagA diagB)
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1400000

open MvPolynomial
variable (G : B1 a b 1)
structure Families where
  A : ∀ j, Fin (sigmaA G 0 j) → Tail a b
  B : ∀ j, Fin (sigmaB G 0 j) → Tail a b
  posA : ∀ j, 1 ≤ j → j ≤ min a b → ∀ k, PosA G j (A j k)
  posB : ∀ j, 1 ≤ j → j ≤ min a b → ∀ k, PosB G j (B j k)
  indA : ∀ j, 1 ≤ j → j ≤ min a b → LinearIndependent (K a b) (fun k => (A j k).e j)
  indB : ∀ j, 1 ≤ j → j ≤ min a b → LinearIndependent (K a b) (fun k => (B j k).e j)
variable {G}

def firstA (a b j : ℕ) : Pred := fun x y s t =>
  x+j < a ∧ y+j ≤ b ∧ s < a ∧ t+1=b
def lastA (a b j i : ℕ) : Pred := fun x y s t =>
  x+i ≤ a ∧ y+j ≤ b ∧ s+1=a ∧ t<b

theorem PosA.split (z : PosA G j T) (hm : 1 ≤ b) (i : ℕ) :
    ∃ p ∈ span a b (firstA a b j), ∃ q ∈ span a b (OddPairs.lastA a b j i),
      T.e i = X 3 * p + q := by
  have h := z.kind i
  generalize T.e i = f at h ⊢
  induction h using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨x,y,s,t,⟨hy,hi⟩,rfl⟩ := m
    rcases hi with ⟨hx,hs,ht⟩|h
    · refine ⟨mono x y s (b-1),mono_mem (by unfold firstA;omega),0,Submodule.zero_mem _,?_⟩
      rw [show t=b-1+1 by omega,add_zero]
      simp only [mono,pow_succ];ring
    exact ⟨0,Submodule.zero_mem _,mono x y s t,mono_mem (by unfold OddPairs.lastA;omega),by rw [mul_zero,zero_add]⟩
  | zero => exact ⟨0,Submodule.zero_mem _,0,Submodule.zero_mem _,by simp⟩
  | add _ _ _ _ h k =>
    obtain ⟨p,hp,q,hq,rfl⟩ := h
    obtain ⟨u,hu,w,hw,rfl⟩ := k
    exact ⟨_,Submodule.add_mem _ hp hu,_,Submodule.add_mem _ hq hw,by ring⟩
  | smul c _ _ h =>
    obtain ⟨p,hp,q,hq,rfl⟩ := h
    exact ⟨_,Submodule.smul_mem _ c hp,_,Submodule.smul_mem _ c hq,by rw [smul_add,mul_smul_comm]⟩

def PosA.p (z : PosA G j T) (hm : 1 ≤ b) (i : ℕ) := if i=0 ∨ j < i then 0 else (z.split hm i).choose
def PosA.q (z : PosA G j T) (hm : 1 ≤ b) (i : ℕ) := if j < i then 0 else (z.split hm i).choose_spec.2.choose

theorem PosA.parts (z : PosA G j T) (hm : 1 ≤ b) (i : ℕ) :
    z.p hm i ∈ span a b (firstA a b j) ∧ z.q hm i ∈ span a b (OddPairs.lastA a b j i) := by
  unfold p q
  constructor
  · split
    · exact Submodule.zero_mem _
    exact (z.split hm i).choose_spec.1
  split
  · exact Submodule.zero_mem _
  exact (z.split hm i).choose_spec.2.choose_spec.1

theorem PosA.combine (z : PosA G j T) (hm : 1 ≤ b) (i : ℕ) (hi : 0 < i) :
    T.e i = X 3 * z.p hm i + z.q hm i := by
  by_cases h : j < i
  · have eq := T.recurs i
    rw [z.high _ h,z.high _ (by omega),mul_zero,add_zero] at eq
    simp [p,q,h,←eq]
  simp only [p,q,if_neg h,if_neg (show ¬(i=0 ∨ j < i) by omega)]
  exact (z.split hm i).choose_spec.2.choose_spec.2

def PosA.shift (z : PosA G j T) (hm : 1 ≤ b) : Tail a b where
  e i := X 2 * z.q hm (i+1) + z.p hm i
  r i := X 2 * T.r (i+1) + z.p hm i
  recurs i := by rw [T.recurs (i+1),z.combine hm _ (by omega)];unfold v;ring
  finite := ⟨j+1,fun i hi => by simp [z.high (i+1) (by omega),p,show j < i by omega]⟩

theorem PosA.shift_zero (z : PosA G j T) (hm : 1 ≤ b) :
    (z.shift hm).r 0 = X 2 * T.r 1 := by simp [shift,p]

theorem PosA.shift_at (z : PosA G j T) (hm : 1 ≤ b) (hi : 0 < i) :
    X 3 * (z.shift hm).r i = T.r i + z.q hm i := by
  rw [T.recurs i,z.combine hm _ hi,add_right_comm (_ + _) _ (z.q hm i),
    add_assoc (_ * z.p hm i),CharTwo.add_self_eq_zero,add_zero]
  unfold shift v;dsimp;ring

def firstB (a b j : ℕ) : Pred := fun x y s t =>
  y+j < b ∧ x+j ≤ a ∧ t < b ∧ s+1=a
def lastB (a b j i : ℕ) : Pred := fun x y s t =>
  y+i ≤ b ∧ x+j ≤ a ∧ t+1=b ∧ s<a

theorem PosB.split (z : PosB G j T) (hm : 1 ≤ a) (i : ℕ) :
    ∃ p ∈ span a b (firstB a b j), ∃ q ∈ span a b (OddPairs.lastB a b j i),
      T.e i = X 2 * p + q := by
  have h := z.kind i
  generalize T.e i = f at h ⊢
  induction h using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨x,y,s,t,⟨hy,hi⟩,rfl⟩ := m
    rcases hi with ⟨hx,hs,ht⟩|h
    · refine ⟨mono x y (a-1) t,mono_mem (by unfold firstB;omega),0,Submodule.zero_mem _,?_⟩
      rw [show s=a-1+1 by omega,add_zero]
      simp only [mono,pow_succ];ring
    exact ⟨0,Submodule.zero_mem _,mono x y s t,mono_mem (by unfold OddPairs.lastB;omega),by rw [mul_zero,zero_add]⟩
  | zero => exact ⟨0,Submodule.zero_mem _,0,Submodule.zero_mem _,by simp⟩
  | add _ _ _ _ h k =>
    obtain ⟨p,hp,q,hq,rfl⟩ := h
    obtain ⟨u,hu,w,hw,rfl⟩ := k
    exact ⟨_,Submodule.add_mem _ hp hu,_,Submodule.add_mem _ hq hw,by ring⟩
  | smul c _ _ h =>
    obtain ⟨p,hp,q,hq,rfl⟩ := h
    exact ⟨_,Submodule.smul_mem _ c hp,_,Submodule.smul_mem _ c hq,by rw [smul_add,mul_smul_comm]⟩

def PosB.p (z : PosB G j T) (hm : 1 ≤ a) (i : ℕ) := if i=0 ∨ j < i then 0 else (z.split hm i).choose
def PosB.q (z : PosB G j T) (hm : 1 ≤ a) (i : ℕ) := if j < i then 0 else (z.split hm i).choose_spec.2.choose

theorem PosB.parts (z : PosB G j T) (hm : 1 ≤ a) (i : ℕ) :
    z.p hm i ∈ span a b (firstB a b j) ∧ z.q hm i ∈ span a b (OddPairs.lastB a b j i) := by
  unfold p q
  constructor
  · split
    · exact Submodule.zero_mem _
    exact (z.split hm i).choose_spec.1
  split
  · exact Submodule.zero_mem _
  exact (z.split hm i).choose_spec.2.choose_spec.1

theorem PosB.combine (z : PosB G j T) (hm : 1 ≤ a) (i : ℕ) (hi : 0 < i) :
    T.e i = X 2 * z.p hm i + z.q hm i := by
  by_cases h : j < i
  · have eq := T.recurs i
    rw [z.high _ h,z.high _ (by omega),mul_zero,add_zero] at eq
    simp [p,q,h,←eq]
  simp only [p,q,if_neg h,if_neg (show ¬(i=0 ∨ j < i) by omega)]
  exact (z.split hm i).choose_spec.2.choose_spec.2

def PosB.shift (z : PosB G j T) (hm : 1 ≤ a) : Tail a b where
  e i := X 3 * z.q hm (i+1) + z.p hm i
  r i := X 3 * T.r (i+1) + z.p hm i
  recurs i := by rw [T.recurs (i+1),z.combine hm _ (by omega)];unfold v;ring
  finite := ⟨j+1,fun i hi => by simp [z.high (i+1) (by omega),p,show j < i by omega]⟩

theorem PosB.shift_zero (z : PosB G j T) (hm : 1 ≤ a) :
    (z.shift hm).r 0 = X 3 * T.r 1 := by simp [shift,p]

theorem PosB.shift_at (z : PosB G j T) (hm : 1 ≤ a) (hi : 0 < i) :
    X 2 * (z.shift hm).r i = T.r i + z.q hm i := by
  rw [T.recurs i,z.combine hm _ hi,add_right_comm (_ + _) _ (z.q hm i),
    add_assoc (_ * z.p hm i),CharTwo.add_self_eq_zero,add_zero]
  unfold shift v;dsimp;ring

end
end Harborth.OddPairs
end

/-! ### GridEdge -/
section
namespace Harborth.OddPairs
open Finset Harborth.OddGrid Harborth.OddGrid.Slot
open Harborth.OddGrid.Slot.Lim (diagA diagB)
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1400000

open MvPolynomial

theorem PosA.shape (z : PosA G j T) (hm : 1 ≤ b) (i : ℕ) :
    (z.shift hm).e i ∈ span a b (shapeB a b i) := by
  apply Submodule.add_mem
  · by_cases h : j < i+1
    · simp [q,h]
    rw [show (X 2 : Poly a b) = mono 0 0 1 0 by simp [mono]]
    exact mono_span _ _ _ _ (z.parts hm (i+1)).2 (by unfold shapeB OddPairs.lastA;intros;omega)
  by_cases h : i=0 ∨ j < i
  · simp [p,h]
  exact span_mono (by unfold firstA shapeB;intros;omega) (z.parts hm i).1

theorem PosA.free (z : PosA G j T) (hm : 1 ≤ b) (i : ℕ)
    {E : Poly a b} (he : E ∈ span a b (fun _ _ s t => s < a ∧ t < b)) :
    M G (wz * z.p hm i * E) = 0 ∧ M G (wz * z.q hm i * E) = 0 := by
  rw [mul_assoc,mul_assoc wz]
  exact ⟨pre_free G (span_mul (z.parts hm i).1 he (by unfold firstA;intros;omega)),
    pre_free G (span_mul (z.parts hm i).2 he (by unfold OddPairs.lastA;intros;omega))⟩

theorem PosA.basic (z : PosA G j T) (i : ℕ) {x y s t : ℕ}
    (hx : x < a+j) (_hy : y < b+j) (hs : s ≤ a) (_ht : t ≤ b) (hl : y+1 < b+j ∧ t < b) :
    M G (wz * T.r i * mono x y s t) = 0 := by
  by_cases hi : j < i
  · simp [z.high i hi]
  have mem : eta * mono x y s t ∈ span a b (box a b j) := by
    rw [show (eta : Poly a b) = mono 0 1 0 0 + mono 0 0 0 1 by simp [eta,mono],add_mul,mono_mul,mono_mul]
    exact Submodule.add_mem _ (mono_mem (by unfold box;omega)) (mono_mem (by unfold box;omega))
  have e := z.test (j-i) _ mem (by intro p q r; simp [atPair,eta,CharTwo.add_self_eq_zero])
  rw [z.tail i (by omega)] at e
  rw [←e];congr 1;change xi * eta * _ * _ = _;ring

theorem PosA.edge (z : PosA G j T) (hm : 1 ≤ b) (hj : 1 ≤ j)
    (x y u : ℕ) (hx : x < a+j) (hy : y < b+j) (hu : u < a) :
    M G (wz * (z.shift hm).r j * mono x y u b) = 0 := by
  let E : Poly a b := mono x y u (b-1)
  have mem : E ∈ span a b (fun _ _ s t => s < a ∧ t < b) := mono_mem (by omega)
  have test : M G (wz * T.r j * E) = 0 := by
    rw [T.recurs j,z.high _ (by omega),mul_zero,add_zero]
    have lo : M G (xi * T.e j * mono x (y+1) u (b-1)) = 0 := by
      rw [mul_assoc]
      apply free_target
      apply span_mul Lim.xi_mem (R:=fun _ _ s t => s < 2*a ∧ t < 2*b)
        (span_mul (R:=fun _ _ s t => s+1 < 2*a ∧ t < 2*b) (z.kind j) (mono_mem (P:=fun _ _ s t => s < a ∧ t < b) (by omega))
        (by unfold kindA;intros;omega)) (by intros;omega)
    have sum : eta * E = mono x (y+1) u (b-1) + mono x y u b := by
      conv_rhs => rhs; arg 4; rw [show b=b-1+1 by omega]
      simp only [eta,E,mono,pow_succ];ring
    rw [show wz * T.e j * E = xi * T.e j * (eta * E) by change xi * eta * _ * _ = _;ring,
      sum,mul_add,map_add,lo,z.primary x y u hx hy hu,add_zero]
  have eq : mono x y u b = X 3 * E := by
    conv_lhs => arg 4; rw [show b=b-1+1 by omega]
    simp only [E,mono,pow_succ];ring
  rw [eq,←mul_assoc, mul_assoc wz, mul_comm _ (X 3),z.shift_at hm hj,mul_add,add_mul,map_add,
    test,(z.free hm j mem).2,add_zero]

theorem PosB.shape (z : PosB G j T) (hm : 1 ≤ a) (i : ℕ) :
    (z.shift hm).e i ∈ span a b (shapeA a b i) := by
  apply Submodule.add_mem
  · by_cases h : j < i+1
    · simp [q,h]
    rw [show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono]]
    exact mono_span _ _ _ _ (z.parts hm (i+1)).2 (by unfold shapeA OddPairs.lastB;intros;omega)
  by_cases h : i=0 ∨ j < i
  · simp [p,h]
  exact span_mono (by unfold firstB shapeA;intros;omega) (z.parts hm i).1

theorem PosB.free (z : PosB G j T) (hm : 1 ≤ a) (i : ℕ)
    {E : Poly a b} (he : E ∈ span a b (fun _ _ s t => s < a ∧ t < b)) :
    M G (wz * z.p hm i * E) = 0 ∧ M G (wz * z.q hm i * E) = 0 := by
  rw [mul_assoc,mul_assoc wz]
  exact ⟨pre_free G (span_mul (z.parts hm i).1 he (by unfold firstB;intros;omega)),
    pre_free G (span_mul (z.parts hm i).2 he (by unfold OddPairs.lastB;intros;omega))⟩

theorem PosB.basic (z : PosB G j T) (i : ℕ) {x y s t : ℕ}
    (_hx : x < a+j) (hy : y < b+j) (_hs : s ≤ a) (ht : t ≤ b) (hl : x+1 < a+j ∧ s < a) :
    M G (wz * T.r i * mono x y s t) = 0 := by
  by_cases hi : j < i
  · simp [z.high i hi]
  have mem : xi * mono x y s t ∈ span a b (box a b j) := by
    rw [show (xi : Poly a b) = mono 1 0 0 0 + mono 0 0 1 0 by simp [xi,mono],add_mul,mono_mul,mono_mul]
    exact Submodule.add_mem _ (mono_mem (by unfold box;omega)) (mono_mem (by unfold box;omega))
  have e := z.test (j-i) _ mem (by intro p q r; simp [atPair,xi,CharTwo.add_self_eq_zero])
  rw [z.tail i (by omega)] at e
  rw [←e];congr 1;change xi * eta * _ * _ = _;ring

theorem PosB.edge (z : PosB G j T) (hm : 1 ≤ a) (hj : 1 ≤ j)
    (x y u : ℕ) (hx : x < a+j) (hy : y < b+j) (hu : u < b) :
    M G (wz * (z.shift hm).r j * mono x y a u) = 0 := by
  let E : Poly a b := mono x y (a-1) u
  have mem : E ∈ span a b (fun _ _ s t => s < a ∧ t < b) := mono_mem (by omega)
  have test : M G (wz * T.r j * E) = 0 := by
    rw [T.recurs j,z.high _ (by omega),mul_zero,add_zero]
    have lo : M G (eta * T.e j * mono (x+1) y (a-1) u) = 0 := by
      rw [mul_assoc]
      apply free_target
      apply span_mul Lim.eta_mem (R:=fun _ _ s t => s < 2*a ∧ t < 2*b)
        (span_mul (R:=fun _ _ s t => s < 2*a ∧ t+1 < 2*b) (z.kind j) (mono_mem (P:=fun _ _ s t => s < a ∧ t < b) (by omega))
        (by unfold kindB;intros;omega)) (by intros;omega)
    have sum : xi * E = mono (x+1) y (a-1) u + mono x y a u := by
      conv_rhs => rhs; arg 3; rw [show a=a-1+1 by omega]
      simp only [xi,E,mono,pow_succ];ring
    rw [show wz * T.e j * E = eta * T.e j * (xi * E) by change xi * eta * _ * _ = _;ring,
      sum,mul_add,map_add,lo,z.primary x y u hx hy hu,add_zero]
  have eq : mono x y a u = X 2 * E := by
    conv_lhs => arg 3; rw [show a=a-1+1 by omega]
    simp only [E,mono,pow_succ];ring
  rw [eq,←mul_assoc, mul_assoc wz, mul_comm _ (X 2),z.shift_at hm hj,mul_add,add_mul,map_add,
    test,(z.free hm j mem).2,add_zero]

end
end Harborth.OddPairs
end

/-! ### GridTests -/
section
namespace Harborth.OddPairs
open Finset Harborth.OddGrid Harborth.OddGrid.Slot
open Harborth.OddGrid.Slot.Lim (diagA diagB)
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1400000

open MvPolynomial

theorem PosA.above (z : PosA G j T) (hm : 1 ≤ b) (hi : j < i) :
    (z.shift hm).r i = 0 := by
  simp [shift,z.high _ (show j < i+1 by omega),p,hi]

theorem PosA.back (z : PosA G j T) (hm : 1 ≤ b) (hi : 0 < i)
    (x y u : ℕ) (hu : u < a) :
    M G (wz * (z.shift hm).r i * mono x y u b) =
      M G (wz * T.r i * mono x y u (b-1)) := by
  let E : Poly a b := mono x y u (b-1)
  have mem : E ∈ span a b (fun _ _ s t => s < a ∧ t < b) := mono_mem (by omega)
  have eq : mono x y u b = X 3 * E := by
    conv_lhs => arg 4;rw [show b=b-1+1 by omega]
    simp only [E,mono,pow_succ];ring
  rw [eq,←mul_assoc,mul_assoc wz,mul_comm _ (X 3),z.shift_at hm hi,mul_add,add_mul,
    map_add,(z.free hm i mem).2,add_zero]

theorem PosA.van (z : PosA G j T) (hm : 1 ≤ b) (hj : 1 ≤ j)
    (i : ℕ) (E : Poly a b) (he : E ∈ span a b (testB a b i)) :
    M G (wz * (z.shift hm).r i * E) = 0 := by
  by_cases hi : j < i
  · simp [z.above hm hi]
  apply Transfer.span_test he
  intro x y s t h
  unfold testB at h
  rcases h with ⟨_,_,h|h⟩
  · simp only [shift,mul_add,add_mul,map_add]
    rw [(z.free hm i (E:=mono x y s t) (mono_mem (by omega))).1,add_zero]
    by_cases h' : j=i
    · simp [z.high (i+1) (by omega)]
    rw [← z.basic (i+1) (x:=x) (y:=y) (s:=s+1) (t:=t)
      (by omega) (by omega) (by omega) (by omega) (by omega)]
    congr 1;simp only [mono,pow_succ];ring
  obtain ⟨hi',eq,_⟩ := h
  subst t
  by_cases h' : j=i
  · subst i;exact z.edge hm hj _ _ _ (by omega) (by omega) (by omega)
  rw [z.back hm hi' _ _ _ (by omega)]
  exact z.basic i (by omega) (by omega) (by omega) (by omega) (by omega)

theorem PosB.above (z : PosB G j T) (hm : 1 ≤ a) (hi : j < i) :
    (z.shift hm).r i = 0 := by
  simp [shift,z.high _ (show j < i+1 by omega),p,hi]

theorem PosB.back (z : PosB G j T) (hm : 1 ≤ a) (hi : 0 < i)
    (x y u : ℕ) (hu : u < b) :
    M G (wz * (z.shift hm).r i * mono x y a u) =
      M G (wz * T.r i * mono x y (a-1) u) := by
  let E : Poly a b := mono x y (a-1) u
  have mem : E ∈ span a b (fun _ _ s t => s < a ∧ t < b) := mono_mem (by omega)
  have eq : mono x y a u = X 2 * E := by
    conv_lhs => arg 3;rw [show a=a-1+1 by omega]
    simp only [E,mono,pow_succ];ring
  rw [eq,←mul_assoc,mul_assoc wz,mul_comm _ (X 2),z.shift_at hm hi,mul_add,add_mul,
    map_add,(z.free hm i mem).2,add_zero]

theorem PosB.van (z : PosB G j T) (hm : 1 ≤ a) (hj : 1 ≤ j)
    (i : ℕ) (E : Poly a b) (he : E ∈ span a b (testA a b i)) :
    M G (wz * (z.shift hm).r i * E) = 0 := by
  by_cases hi : j < i
  · simp [z.above hm hi]
  apply Transfer.span_test he
  intro x y s t h
  unfold testA at h
  rcases h with ⟨_,_,h|h⟩
  · simp only [shift,mul_add,add_mul,map_add]
    rw [(z.free hm i (E:=mono x y s t) (mono_mem (by omega))).1,add_zero]
    by_cases h' : j=i
    · simp [z.high (i+1) (by omega)]
    rw [← z.basic (i+1) (x:=x) (y:=y) (s:=s) (t:=t+1)
      (by omega) (by omega) (by omega) (by omega) (by omega)]
    congr 1;simp only [mono,pow_succ];ring
  obtain ⟨hi',eq,_⟩ := h
  subst s
  by_cases h' : j=i
  · subst i;exact z.edge hm hj _ _ _ (by omega) (by omega) (by omega)
  rw [z.back hm hi' _ _ _ (by omega)]
  exact z.basic i (by omega) (by omega) (by omega) (by omega) (by omega)

end
end Harborth.OddPairs
end

/-! ### GridPair -/
section
namespace Harborth.OddPairs
open Finset Harborth.OddGrid Harborth.OddGrid.Slot
open Harborth.OddGrid.Slot.Lim (diagA diagB)
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1400000

open MvPolynomial
theorem v_rotate (L : Poly a b) (N U D V : ℕ → Poly a b) (m n : ℕ)
    (start : U 0 = N 0) (step : ∀ m, U (m+1) = N (m+1) + v * U m)
    (step' : ∀ n, V (n+1) = D (n+1) + v * V n)
    (left : ∀ i n, M G (U i * (L * D n)) = 0)
    (right : ∀ i ≤ m, ∀ n, M G (V n * (L * N i)) = 0) :
    M G (U m * (L * (v * V n))) = 0 := by
  have eq := Lim.rotate L N U D V m start step step' left right (n+1)
  rwa [step',mul_add,mul_add,map_add,left,zero_add] at eq

theorem pair_one (z : PosA G 1 S) (w : PosB G 1 T) (hb : 1 ≤ b) (ha : 1 ≤ a) :
    M G (wz * (z.shift hb).r 0 * (w.shift ha).r 0) = 0 := by
  have low : M G (wz * S.r 1 * T.e 0) = 0 := by
    apply Transfer.span_test (w.kind 0)
    intro x y s t h
    unfold kindB at h
    by_cases h' : y < b
    · exact z.basic 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show t=b-1 by omega,←z.back hb (by omega : 0 < 1) x y s (by omega)]
    exact z.edge hb le_rfl x y s (by omega) (by omega) (by omega)
  have top := w.test (1-0) (z.N 0)
    (span_mono (by unfold box;intros;omega) (z.bounds 0)) (z.diag 0)
  have eq := z.tail 1 le_rfl
  rw [Nat.sub_self,z.start] at eq
  rw [w.tail 0 (by omega),eq] at top
  have h : M G (wz * S.r 1 * T.r 0) = 0 := by
    rw [←top];congr 1;change xi * eta * _ * _ = _;ring
  rw [T.recurs 0,mul_add,map_add,low,zero_add] at h
  rw [z.shift_zero,w.shift_zero,←h];congr 1;unfold v;ring

theorem PosA.pair_main (z : PosA G j S) (w : PosB G k T) (hm : 1 ≤ b) (hc : 1 ≤ a)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hg : g ≤ i-1) (hh : h ≤ i) (room : 2 ≤ j ∨ j ≤ i) :
    M G (wz * mono h g 0 0 * (z.shift hm).r i * (w.shift hc).r 0) = 0 := by
  by_cases hi : j < i
  · simp [z.above hm hi]
  let L : Poly a b := mono h g 0 0
  have extra : M G (wz * L * z.p hm i * (w.shift hc).r 0) = 0 := by
    have u := w.van hc hk 0 (L * z.p hm i)
      (mono_span _ _ _ _ (z.parts hm i).1 (by unfold testA firstA;intros;omega))
    rw [←u];congr 1;ring
  change M G (wz * L * (X 2 * S.r (i+1) + z.p hm i) * _) = 0
  rw [mul_add,add_mul,map_add,extra,add_zero,w.shift_zero]
  by_cases ij : j=i
  · simp [z.high (i+1) (by omega)]
  have left (p q) : M G (z.U p * (L * w.N q)) = 0 := by
    apply z.test
    · exact mono_span _ _ _ _ (w.bounds q) (by unfold box;intros;omega)
    intro x y r;rw [at_mul,w.diag q,mul_zero]
  have right (p) (hp : p ≤ j-(i+1)) (q) : M G (w.U q * (L * z.N p)) = 0 := by
    apply w.test
    · exact mono_span _ _ _ _ (z.bounds p) (by unfold box;intros;omega)
    intro x y r;rw [at_mul,z.diag p,mul_zero]
  have eq := v_rotate L z.N z.U w.N w.U (j-(i+1)) (k-1) z.start z.step w.step left right
  rw [z.tail (i+1) (by omega),w.tail 1 hk] at eq
  rw [←eq];congr 1;unfold v;change xi * eta * _ * _ * _ = _;ring

theorem PosB.pair_main (z : PosB G j S) (w : PosA G k T) (hm : 1 ≤ a) (hc : 1 ≤ b)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hg : g ≤ i-1) (hh : h ≤ i) (room : 2 ≤ j ∨ j ≤ i) :
    M G (wz * mono g h 0 0 * (z.shift hm).r i * (w.shift hc).r 0) = 0 := by
  by_cases hi : j < i
  · simp [z.above hm hi]
  let L : Poly a b := mono g h 0 0
  have extra : M G (wz * L * z.p hm i * (w.shift hc).r 0) = 0 := by
    have u := w.van hc hk 0 (L * z.p hm i)
      (mono_span _ _ _ _ (z.parts hm i).1 (by unfold testB firstB;intros;omega))
    rw [←u];congr 1;ring
  change M G (wz * L * (X 3 * S.r (i+1) + z.p hm i) * _) = 0
  rw [mul_add,add_mul,map_add,extra,add_zero,w.shift_zero]
  by_cases ij : j=i
  · simp [z.high (i+1) (by omega)]
  have left (p q) : M G (z.U p * (L * w.N q)) = 0 := by
    apply z.test
    · exact mono_span _ _ _ _ (w.bounds q) (by unfold box;intros;omega)
    intro x y r;rw [at_mul,w.diag q,mul_zero]
  have right (p) (hp : p ≤ j-(i+1)) (q) : M G (w.U q * (L * z.N p)) = 0 := by
    apply w.test
    · exact mono_span _ _ _ _ (z.bounds p) (by unfold box;intros;omega)
    intro x y r;rw [at_mul,z.diag p,mul_zero]
  have eq := v_rotate L z.N z.U w.N w.U (j-(i+1)) (k-1) z.start z.step w.step left right
  rw [z.tail (i+1) (by omega),w.tail 1 hk] at eq
  rw [←eq];congr 1;unfold v;change xi * eta * _ * _ * _ = _;ring

theorem PosA.pair (z : PosA G j S) (w : PosB G k T) (hm : 1 ≤ b) (hc : 1 ≤ a)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hg : g ≤ i-1) (hh : h ≤ i) :
    M G (wz * mono h g 0 0 * (z.shift hm).r i * (w.shift hc).r 0) = 0 := by
  by_cases room : 2 ≤ j ∨ j ≤ i
  · exact z.pair_main w hm hc hj hk hg hh room
  obtain rfl : j=1 := by omega
  obtain rfl : i=0 := by omega
  obtain rfl : h=0 := by omega
  obtain rfl : g=0 := by omega
  by_cases k2 : 2 ≤ k
  · have eq := w.pair_main z hc hm hk hj (i:=0) (g:=0) (h:=0) (by omega) le_rfl (.inl k2)
    rw [←eq];congr 1;ring
  obtain rfl : k=1 := by omega
  rw [show (mono 0 0 0 0 : Poly a b)=1 by simp [mono],mul_one]
  exact pair_one z w hm hc

theorem PosB.pair (z : PosB G j S) (w : PosA G k T) (hm : 1 ≤ a) (hc : 1 ≤ b)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hg : g ≤ i-1) (hh : h ≤ i) :
    M G (wz * mono g h 0 0 * (z.shift hm).r i * (w.shift hc).r 0) = 0 := by
  by_cases room : 2 ≤ j ∨ j ≤ i
  · exact z.pair_main w hm hc hj hk hg hh room
  obtain rfl : j=1 := by omega
  obtain rfl : i=0 := by omega
  obtain rfl : h=0 := by omega
  obtain rfl : g=0 := by omega
  by_cases k2 : 2 ≤ k
  · have eq := w.pair_main z hc hm hk hj (i:=0) (g:=0) (h:=0) (by omega) le_rfl (.inl k2)
    rw [←eq];congr 1;ring
  obtain rfl : k=1 := by omega
  rw [show (mono 0 0 0 0 : Poly a b)=1 by simp [mono],mul_one]
  rw [← pair_one w z hc hm];congr 1;ring

end
end Harborth.OddPairs
end

/-! ### GridSystems -/
section
namespace Harborth.OddPairs
open Finset Harborth.OddGrid Harborth.OddGrid.Slot
open Harborth.OddGrid.Slot.Lim (diagA diagB)
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1400000

open Harborth.OddGrid.Slot.Lim (plus scaleTail)

inductive GenA (G : B1 a b 1) : Tail a b → Prop
  | nil : GenA G (nilTail a b)
  | center {p} (hp : p ∈ central a b) : GenA G (addHead (nilTail a b) p)
  | pos {j : ℕ} {T : Tail a b} (hj : 1 ≤ j) (hm : 1 ≤ a) (z : PosB G j T) : GenA G (z.shift hm)
  | add {S T : Tail a b} (hs : GenA G S) (ht : GenA G T) : GenA G (plus S T)
  | scale (c : K a b) {T : Tail a b} (ht : GenA G T) : GenA G (scaleTail c T)

theorem GenA.dim (z : GenA G T) (i : ℕ) :
    T.e i ∈ span a b (shapeA a b i) := by
  induction z with
  | nil => exact Submodule.zero_mem _
  | center hp =>
    simp only [addHead,nilTail,Pi.zero_apply,zero_add]
    split
    · exact span_mono (by unfold shapeA; intros; omega) hp
    exact Submodule.zero_mem _
  | pos _ hm w => exact w.shape hm i
  | add _ _ u v => exact Submodule.add_mem _ u v
  | scale c _ u => exact Submodule.smul_mem _ c u

theorem GenA.van (z : GenA G T) (i : ℕ) (E : Poly a b) (he : E ∈ span a b (testA a b i)) :
    M G (wz * T.r i * E) = 0 := by
  induction z with
  | nil => simp [nilTail]
  | center hp =>
    simp only [addHead,nilTail,Pi.zero_apply,zero_add]
    split
    · exact central_prod hp (span_mono (by unfold testA;intros;omega) he)
    simp
  | pos hj hm w => exact w.van hm hj i E he
  | add _ _ u v => simp only [plus,mul_add,add_mul,map_add,u,v,add_zero]
  | scale c _ u => simp only [scaleTail,mul_smul_comm,smul_mul_assoc,map_smul,u,smul_zero]

inductive GenB (G : B1 a b 1) : Tail a b → Prop
  | nil : GenB G (nilTail a b)
  
  | pos {j : ℕ} {T : Tail a b} (hj : 1 ≤ j) (hm : 1 ≤ b) (z : PosA G j T) : GenB G (z.shift hm)
  | add {S T : Tail a b} (hs : GenB G S) (ht : GenB G T) : GenB G (plus S T)
  | scale (c : K a b) {T : Tail a b} (ht : GenB G T) : GenB G (scaleTail c T)

theorem GenB.dim (z : GenB G T) (i : ℕ) :
    T.e i ∈ span a b (shapeB a b i) := by
  induction z with
  | nil => exact Submodule.zero_mem _
  
  | pos _ hm w => exact w.shape hm i
  | add _ _ u v => exact Submodule.add_mem _ u v
  | scale c _ u => exact Submodule.smul_mem _ c u

theorem GenB.van (z : GenB G T) (i : ℕ) (E : Poly a b) (he : E ∈ span a b (testB a b i)) :
    M G (wz * T.r i * E) = 0 := by
  induction z with
  | nil => simp [nilTail]
  
  | pos hj hm w => exact w.van hm hj i E he
  | add _ _ u v => simp only [plus,mul_add,add_mul,map_add,u,v,add_zero]
  | scale c _ u => simp only [scaleTail,mul_smul_comm,smul_mul_assoc,map_smul,u,smul_zero]

theorem GenA.mix (s : GenA G S) (t : GenB G T) (hg : g ≤ i-1) (hh : h ≤ i) :
    M G (wz * mono g h 0 0 * S.r i * T.r 0) = 0 := by
  induction s with
  | nil => simp [nilTail]
  | @center p hp =>
    simp only [addHead,nilTail,Pi.zero_apply,zero_add]
    split
    next hi =>
      subst i
      obtain rfl : g=0 := by omega
      obtain rfl : h=0 := by omega
      rw [show (mono 0 0 0 0 : Poly a b) = 1 by simp [mono],mul_one,
        ← t.van 0 p (span_mono (by unfold testB;intros;omega) hp)]
      congr 1;ring
    simp
  | pos hj hm z =>
    induction t with
    | nil => simp [nilTail]
    
    | pos hk hc w => exact z.pair w hm hc hj hk hg hh
    | add _ _ u v => simp only [plus,mul_add,map_add,u,v,add_zero]
    | scale c _ u => simp only [scaleTail,mul_smul_comm,map_smul,u,smul_zero]
  | add _ _ u v => simp only [plus,mul_add,add_mul,map_add,u,v,add_zero]
  | scale c _ u => simp only [scaleTail,mul_smul_comm,smul_mul_assoc,map_smul,u,smul_zero]

theorem GenB.mix (s : GenB G S) (t : GenA G T) (hg : g ≤ i-1) (hh : h ≤ i) :
    M G (wz * mono h g 0 0 * S.r i * T.r 0) = 0 := by
  induction s with
  | nil => simp [nilTail]
  
  | pos hj hm z =>
    induction t with
    | nil => simp [nilTail]
    | @center p hp =>
      simp only [addHead,nilTail,Pi.zero_apply,ite_true,zero_add]
      have u := z.van hm hj i (mono h g 0 0 * p)
        (mono_span _ _ _ _ hp (by unfold testB;intros;omega))
      rw [←u];congr 1;ring
    | pos hk hc w => exact z.pair w hm hc hj hk hg hh
    | add _ _ u v => simp only [plus,mul_add,map_add,u,v,add_zero]
    | scale c _ u => simp only [scaleTail,mul_smul_comm,map_smul,u,smul_zero]
  | add _ _ u v => simp only [plus,mul_add,add_mul,map_add,u,v,add_zero]
  | scale c _ u => simp only [scaleTail,mul_smul_comm,smul_mul_assoc,map_smul,u,smul_zero]

theorem gen_lift (s : GenA G S) (t : GenB G T) :
    Lift G ⟨S,T⟩ ∧ M G (wz * S.r 0 * T.r 0) = 0 := by
  refine ⟨⟨s.dim,t.dim,s.van,t.van,fun _ _ _ hg hh => s.mix t (by omega) hh,
    fun _ _ _ hg hh => t.mix s (by omega) hh⟩,?_⟩
  have h := s.mix t (i:=0) (g:=0) (h:=0) le_rfl le_rfl
  rwa [show (mono 0 0 0 0 : Poly a b)=1 by simp [mono],mul_one] at h

end
end Harborth.OddPairs
end

/-! ### GridGrade -/
section
namespace Harborth.OddPairs
open Finset Harborth.OddGrid Harborth.OddGrid.Slot
open Harborth.OddGrid.Slot.Lim (diagA diagB)
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1400000

open Harborth.OddGrid.Slot.Lim (plus scaleTail)
open MvPolynomial
open Harborth.OddGrid.Slot.Lim.Tagged (Pack shift_li shift lower rev_li extend central_pack)

def allGen (G : B1 a b 1) :
    Submodule (K a b) (Poly a b) where
  carrier := {f | ∃ S T, GenA G S ∧ GenB G T ∧ f = S.r 0 + rev (T.r 0)}
  zero_mem' := ⟨_,_,.nil,.nil,by simp [nilTail,rev]⟩
  add_mem' := by
    rintro _ _ ⟨S,T,h,k,rfl⟩ ⟨U,V,i,j,rfl⟩
    exact ⟨_,_,.add h i,.add k j,by simp only [plus,rev,map_add];ac_rfl⟩
  smul_mem' := by
    rintro c _ ⟨S,T,h,k,rfl⟩
    exact ⟨_,_,.scale c h,.scale c k,by simp [scaleTail,rev,smul_add]⟩

theorem genA {S : Tail a b} (h : GenA G S) : S.r 0 ∈ allGen G :=
  ⟨_,_,h,.nil,by simp [nilTail,rev]⟩

theorem genB {S : Tail a b} (h : GenB G S) : rev (S.r 0) ∈ allGen G :=
  ⟨_,_,.nil,h,by simp [nilTail]⟩

def layer (a b i j : ℕ) : Pred := fun x y s t => x < a+j ∧ y < b+j ∧ s < a+i ∧ t < b+i

def bump (T : Tail a b) (u : Fin 4) : Tail a b where
  e i := X u * T.e (i+1)
  r i := X u * T.r (i+1)
  recurs i := by rw [T.recurs (i+1)];ring
  finite := by
    obtain ⟨n,h⟩ := T.finite
    exact ⟨n,fun i hi => by rw [h _ (by omega),mul_zero]⟩

theorem bump_li {I : Type} {f : I → Poly a b} (j : ℕ) (u : Fin 4)
    (h : LinearIndependent (K a b) f) :
    LinearIndependent (K a b) (fun i => v^j * (X u * f i)) :=
  shift_li j (h.map' (LinearMap.mulLeft _ (X u)) (LinearMap.ker_eq_bot.mpr fun _ _ he =>
    mul_left_cancel₀ (X_ne_zero u) he))

variable {n : ℕ}

theorem PosA.lower (z : PosA G (j+1) T) (hm : 1 ≤ b) :
    (z.shift hm).r 0 + v^j * (X 2 * T.e (j+1)) ∈ span a b (OddPairs.layer a b j j) := by
  rw [z.shift_zero]
  apply Lim.Tagged.lower (T:=bump T 2)
  · simp [bump,z.high _ (show j+1+1 > j+1 by omega)]
  intro i hi
  apply Lim.Tagged.shift
    (P:=fun x y s t => x < a ∧ y < b ∧ s ≤ a ∧ t ≤ b)
  · change X 2 * T.e (i+1) ∈ _
    rw [show (X 2 : Poly a b) = mono 0 0 1 0 by simp [mono]]
    exact mono_span _ _ _ _ (z.kind (i+1)) (by unfold kindA;intros;omega)
  unfold OddPairs.layer;intros;omega

theorem PosA.highest (z : PosA G (j+1) T) :
    v^j * (X 2 * T.e (j+1)) ∈ span a b (fun x y s t =>
      OddPairs.layer a b (j+1) j x y s t ∧ (s = a+j ∨ t = b+j)) := by
  apply Lim.Tagged.shift
    (P:=fun x y s t => x < a ∧ y < b ∧ s ≤ a ∧ t ≤ b ∧ (s=a ∨ t=b))
  · rw [show (X 2 : Poly a b) = mono 0 0 1 0 by simp [mono]]
    exact mono_span _ _ _ _ (z.kind (j+1)) (by unfold kindA;intros;omega)
  unfold OddPairs.layer;intros;omega

theorem PosB.lower (z : PosB G (j+1) T) (hm : 1 ≤ a) :
    (z.shift hm).r 0 + v^j * (X 3 * T.e (j+1)) ∈ span a b (OddPairs.layer a b j j) := by
  rw [z.shift_zero]
  apply Lim.Tagged.lower (T:=bump T 3)
  · simp [bump,z.high _ (show j+1+1 > j+1 by omega)]
  intro i hi
  apply Lim.Tagged.shift
    (P:=fun x y s t => x < a ∧ y < b ∧ s ≤ a ∧ t ≤ b)
  · change X 3 * T.e (i+1) ∈ _
    rw [show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono]]
    exact mono_span _ _ _ _ (z.kind (i+1)) (by unfold kindB;intros;omega)
  unfold OddPairs.layer;intros;omega

theorem PosB.highest (z : PosB G (j+1) T) :
    v^j * (X 3 * T.e (j+1)) ∈ span a b (fun x y s t =>
      OddPairs.layer a b (j+1) j x y s t ∧ (s = a+j ∨ t = b+j)) := by
  apply Lim.Tagged.shift
    (P:=fun x y s t => x < a ∧ y < b ∧ s ≤ a ∧ t ≤ b ∧ (s=a ∨ t=b))
  · rw [show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono]]
    exact mono_span _ _ _ _ (z.kind (j+1)) (by unfold kindB;intros;omega)
  unfold OddPairs.layer;intros;omega

theorem addB (F : Families G) (hb : 1 ≤ b) (hj : j+1 ≤ min a b)
    (h : Pack (allGen G) (OddPairs.layer a b (j+1) j) n) :
    Pack (allGen G) (OddPairs.layer a b (j+1) (j+1)) (n+sigmaA G 0 (j+1)) := by
  let z := F.posA (j+1) (by omega) hj
  refine OddGrid.Slot.Lim.Tagged.extend (Q:=fun x y s t => OddPairs.layer a b (j+1) j s t x y ∧ (x = a+j ∨ y = b+j))
    h (fun i => rev (((z i).shift hb).r 0)) _ (rev_li (bump_li j 2 (F.indA (j+1) (by omega) hj)))
    (fun i => genB (.pos (by omega : 1 ≤ j+1) hb (z i))) ?_ ?_ ?_ ?_ ?_
  · intro i
    exact span_rev (z i).highest (by intros; assumption)
  · intro i
    rw [rev,rev,←map_add]
    exact span_rev ((z i).lower hb) (by unfold OddPairs.layer;intros;omega)
  all_goals unfold OddPairs.layer;intros;omega

theorem addA (F : Families G) (ha : 1 ≤ a) (hj : j+1 ≤ min a b)
    (h : Pack (allGen G) (OddPairs.layer a b j j) n) :
    Pack (allGen G) (OddPairs.layer a b (j+1) j) (n+sigmaB G 0 (j+1)) := by
  let z := F.posB (j+1) (by omega) hj
  refine OddGrid.Slot.Lim.Tagged.extend (Q:=fun x y s t => OddPairs.layer a b (j+1) j x y s t ∧ (s = a+j ∨ t = b+j))
    h (fun i => ((z i).shift ha).r 0) _ (bump_li j 3 (F.indB (j+1) (by omega) hj))
    (fun i => genA (.pos (by omega : 1 ≤ j+1) ha (z i))) (fun i => (z i).highest)
    (fun i => (z i).lower ha) ?_ ?_ ?_
  all_goals unfold OddPairs.layer;intros;omega

theorem stages (F : Families G) (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) (hn : n ≤ min a b) :
    Pack (allGen G) (OddPairs.layer a b n n)
      (a^2*b^2 + ∑ i ∈ Finset.range n, (sigmaB G 0 (i+1) + sigmaA G 0 (i+1))) := by
  induction n with
  | zero =>
    have hc : central a b ≤ allGen G := by
      intro p hp
      simpa [addHead,nilTail] using (genA (GenA.center (G:=G) hp))
    rw [show OddPairs.layer a b 0 0 = Lim.Tagged.initial a b by rfl]
    simpa using central_pack hc
  | succ n ih =>
    rw [sum_range_succ,← Nat.add_assoc,← Nat.add_assoc]
    exact addB F hb hn (addA F ha hn (ih (by omega)))

end
end Harborth.OddPairs
end

/-! ### LiftGoal -/
section
namespace Harborth.OddPairs
open Harborth.OddGrid Harborth.OddGrid.Slot
open Harborth.OddGrid.Slot.Lim (diagA diagB topA topB inside S Tm labA labB
  evalA evalB moment reduced Normalized Vect Coeff raw emb tau Ext Index value)
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

def spaceA (G : B1 a b 1) (j : ℕ) := coeffs
  (evalA (labA (a:=a) (b:=b)) (a+1-j) (b+1-j))
  (moment G labA (a+1-j) (b+1-j) (a+j) (b+j))
  (evalB labA (a+j) (b+j))ᵀ
def spaceB (G : B1 a b 1) (j : ℕ) := coeffs
  (evalB (labB (a:=a) (b:=b)) (a+1-j) (b+1-j))
  (moment G labB (a+1-j) (b+1-j) (a+j) (b+j))
  (evalA labB (a+j) (b+j))ᵀ

def limA (G : B1 a b 1) (j : ℕ) := reduced a (fun i => i.2.2.val) (spaceA G j)
def limB (G : B1 a b 1) (j : ℕ) := reduced b (fun i => i.2.2.val) (spaceB G j)

def BuildA (G : B1 a b 1) := ∀ j, 1 ≤ j → j ≤ a →
  ∀ u ∈ limA G j, ∃ T : Tail a b, Nonempty (PosA G j T) ∧
    xi * T.e j + topA u ∈ span a b (inside a b)

def BuildB (G : B1 a b 1) := ∀ j, 1 ≤ j → j ≤ b →
  ∀ u ∈ limB G j, ∃ T : Tail a b, Nonempty (PosB G j T) ∧
    eta * T.e j + topB u ∈ span a b (inside a b)

def DivideA (a b : ℕ) := ∀ j, 1 ≤ j → j ≤ a →
  ∀ D ∈ span a b (fun x y s t => y+j≤b ∧ t=b ∧
    ((s<a ∧ x+j≤a) ∨ (s=a ∧ x≤a))), diagA D →
    ∃ U ∈ span a b (fun x y s t => y+j≤b ∧ t=b ∧ s<a ∧ x+j<a), D = xi * U

def DivideB (a b : ℕ) := ∀ j, 1 ≤ j → j ≤ b →
  ∀ D ∈ span a b (fun x y s t => x+j≤a ∧ s=a ∧
    ((t<b ∧ y+j≤b) ∨ (t=b ∧ y≤b))), diagB D →
    ∃ U ∈ span a b (fun x y s t => x+j≤a ∧ s=a ∧ t<b ∧ y+j<b), D = eta * U
end
end Harborth.OddPairs
end

/-! ### LiftDual -/
section
namespace Harborth.OddPairs
open Harborth.OddGrid Harborth.OddGrid.Slot
open Harborth.OddGrid.Slot.Lim (diagA diagB topA topB inside S Tm labA labB
  evalA evalB moment reduced Normalized Vect Coeff raw emb tau Ext Index value)
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

open Harborth.OddGrid.Slot.Lim (dual raw_eval x_ne y_ne gridA gridB rational rationalA rationalB pow_adjust)
variable {P : Coeff a b (a+1-j) (b+1-j)} {f : Vect a b (a+1-j) (b+1-j)} {G : B1 a b 1}
lemma mulA (hf : f ∈ spaceA G j) (hj : j ≤ a) :
    ∃ c : O b → O a → Ext a b, ∀ (e : Fin (a+j)) (g : Fin (b+j)) (h : Fin (a+b+1)),
      raw G labA f e.val g.val h.val =
      ∑ q : O b, emb a b (y q) ^ g.val * (emb a b (y q))⁻¹ ^ h.val *
        ∑ p : O a, emb a b (x p) ^ e.val * c q p := by
  obtain ⟨d,k⟩ := hf.2
  choose c hc using fun q : O b => dual ((emb a b).injective.comp xin)
    (m:=a+j) (by omega) (fun i => d (q,i))
  refine ⟨c,?_⟩
  intro e g h
  rw [← raw_eval G labA f e g h,← k]
  simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply,evalB,of_apply]
  simp [labA,Fintype.sum_prod_type,ite_mul]
  apply sum_congr rfl; intro q _
  rw [hc q e];rfl

lemma ratA (hn : Normalized a f P) (hf : f ∈ spaceA G j) (hj : j ≤ a)
    (D : Poly a b) (hD : D ∈ span a b (box a b j)) (hd : diagB D) :
    rational G (gridA P) D = 0 := by
  obtain ⟨c,hc⟩ := mulA hf hj
  choose w hw using fun q : O b => dual ((emb a b).injective.comp xin)
    (m:=a+1) (by omega) (fun i => (Lim.tau a b * emb a b (y q))⁻¹ ^ i.val)
  let R := ∏ t : O b, emb a b (y t)
  have hz : R ≠ 0 := prod_ne_zero_iff.mpr fun t _ =>
    (map_ne_zero_iff _ (emb a b).injective).mpr (y_ne t)
  suffices he : R * rational G (gridA P) D =
      Lim.tau a b ^ (2*a) * ∑ q, ∑ p, ∑ s,
        emb a b (atPair (p,q) (s,q) D) * c q p * w q s * (emb a b (y q))⁻¹ ^ b by
    apply mul_left_cancel₀ hz
    rw [he]
    simp [hd _ _ _]
  clear hd
  induction hD using Submodule.span_induction with
  | mem z h =>
    obtain ⟨e,g,h,d,⟨he,hg,ha,db⟩,rfl⟩ := h
    unfold R
    rw [rationalA G hn e g h d ha db,
      hc ⟨e,he⟩ ⟨g,by omega⟩ ⟨b+h-d,by omega⟩]
    simp only [mul_sum]
    apply sum_congr rfl;intro q _
    apply sum_congr rfl;intro p _
    have hw' : (Lim.tau a b * emb a b (y q))⁻¹ ^ h =
        ∑ s : O a, emb a b (x s) ^ h * w q s := hw q ⟨h,by omega⟩
    simp only [at_mono,map_mul,map_pow]
    calc
      _ = Lim.tau a b ^ (2*a) * emb a b (x p) ^ e * emb a b (y q) ^ g * c q p *
          ((Lim.tau a b)⁻¹ ^ h * (emb a b (y q))⁻¹ ^ (b+h-d)) := by ring
      _ = _ := by
        rw [pow_adjust _ _ ((map_ne_zero_iff _ (emb a b).injective).mpr (y_ne q)) h d db,hw']
        simp only [mul_sum,sum_mul]
        apply sum_congr rfl;intros;ring
  | zero => simp [rational]
  | add x y _ _ ex ey => simp only [rational,map_add,mul_add,add_mul,sum_add_distrib] at *;rw [ex,ey]
  | smul r x _ ex =>
    convert congrArg (emb a b r * ·) ex using 1 <;>
      simp only [rational,map_smul,smul_eq_mul,map_mul,mul_sum] <;>
      repeat' (apply sum_congr rfl;intros)
    all_goals ring
lemma mulB (hf : f ∈ spaceB G j) (hj : j ≤ b) :
    ∃ c : O a → O b → Ext a b, ∀ (e : Fin (a+j)) (g : Fin (b+j)) (h : Fin (a+b+1)),
      raw G labB f e.val g.val h.val =
      ∑ q : O a, emb a b (x q) ^ e.val * (emb a b (x q))⁻¹ ^ h.val *
        ∑ p : O b, emb a b (y p) ^ g.val * c q p := by
  obtain ⟨d,k⟩ := hf.2
  choose c hc using fun q : O a => dual ((emb a b).injective.comp yin)
    (m:=b+j) (by omega) (fun i => d (q,i))
  refine ⟨c,?_⟩
  intro e g h
  rw [← raw_eval G labB f e g h,← k]
  simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply,evalA,of_apply]
  simp [labB,Fintype.sum_prod_type,ite_mul]
  apply sum_congr rfl; intro q _
  rw [hc q g];rfl

lemma ratB (hn : Normalized b f P) (hf : f ∈ spaceB G j) (hj : j ≤ b)
    (D : Poly a b) (hD : D ∈ span a b (box a b j)) (hd : diagA D) :
    rational G (gridB P) D = 0 := by
  obtain ⟨c,hc⟩ := mulB hf hj
  choose w hw using fun q : O a => dual ((emb a b).injective.comp yin)
    (m:=b+1) (by omega) (fun i => (Lim.tau a b * emb a b (x q))⁻¹ ^ i.val)
  let R := ∏ t : O a, emb a b (x t)
  have hz : R ≠ 0 := prod_ne_zero_iff.mpr fun t _ =>
    (map_ne_zero_iff _ (emb a b).injective).mpr (x_ne t)
  suffices he : R * rational G (gridB P) D =
      Lim.tau a b ^ (2*b) * ∑ q, ∑ p, ∑ s,
        emb a b (atPair (q,p) (q,s) D) * c q p * w q s * (emb a b (x q))⁻¹ ^ a by
    apply mul_left_cancel₀ hz
    rw [he]
    simp [hd _ _ _]
  clear hd
  induction hD using Submodule.span_induction with
  | mem z h =>
    obtain ⟨e,g,h,d,⟨he,hg,ha,db⟩,rfl⟩ := h
    unfold R
    rw [rationalB G hn e g h d ha db,
      hc ⟨e,by omega⟩ ⟨g,hg⟩ ⟨a+d-h,by omega⟩]
    simp only [mul_sum]
    apply sum_congr rfl;intro q _
    apply sum_congr rfl;intro p _
    have hw' : (Lim.tau a b * emb a b (x q))⁻¹ ^ d =
        ∑ s : O b, emb a b (y s) ^ d * w q s := hw q ⟨d,by omega⟩
    simp only [at_mono,map_mul,map_pow]
    calc
      _ = Lim.tau a b ^ (2*b) * emb a b (y p) ^ g * emb a b (x q) ^ e * c q p *
          ((Lim.tau a b)⁻¹ ^ d * (emb a b (x q))⁻¹ ^ (a+d-h)) := by ring
      _ = _ := by
        rw [pow_adjust _ _ ((map_ne_zero_iff _ (emb a b).injective).mpr (x_ne q)) d h ha,hw']
        simp only [mul_sum,sum_mul]
        apply sum_congr rfl;intros;ring
  | zero => simp [rational]
  | add x y _ _ ex ey => simp only [rational,map_add,mul_add,add_mul,sum_add_distrib] at *;rw [ex,ey]
  | smul r x _ ex =>
    convert congrArg (emb a b r * ·) ex using 1 <;>
      simp only [rational,map_smul,smul_eq_mul,map_mul,mul_sum] <;>
      repeat' (apply sum_congr rfl;intros)
    all_goals ring
end
end Harborth.OddPairs
end

/-! ### LiftPrim -/
section
namespace Harborth.OddPairs
open Harborth.OddGrid Harborth.OddGrid.Slot
open Harborth.OddGrid.Slot.Lim (diagA diagB topA topB inside S Tm labA labB
  evalA evalB moment reduced Normalized Vect Coeff raw emb tau Ext Index value)
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

open Harborth.OddGrid.Slot.Lim (High interpolate y_ne x_ne gridA gridB rational rationalA rationalB
  GridPoly cutoff_red init tau_ne coeffA coeffB H_A H_B)

lemma rational_red (G : B1 a b 1) (R : GridPoly a b) (D : Poly a b) :
    Red (rational G R D) (init G R D) := by
  apply Red.sum; intro p _
  apply Red.sum; intro q _
  simpa only [Polynomial.coeff_zero_eq_eval_zero,mul_one,Lim.tau] using
    (((Red.const (wt p * wt q * spoke G p q * atPair p q D)).mul (Red.poly (R p q))).mul
      (cutoff_red (x q.1) (y q.2)))

lemma primary {I : Type} [Fintype I] {n h : ℕ} (hh : h < n)
    (G : B1 a b 1) (R : GridPoly a b) (D H : Poly a b) (P : I → Poly a b)
    (v : ∀ p q, (R p q).coeff 0 = atPair p q H)
    (Y : Ext a b) (hy : Y ≠ 0) (r : Ext a b) (s : I → Ext a b) (c : I → K a b)
    (e : r = ∑ i, emb a b (c i) * s i)
    (d : Y * rational G R D = Lim.tau a b ^ (2*n) * (Lim.tau a b)⁻¹ ^ h * r)
    (p : ∀ i, Y * rational G R (P i) = Lim.tau a b ^ (2*n) * (Lim.tau a b)⁻¹ ^ n * s i) :
    M G (H * D) = 0 := by
  have red : Red (rational G R D) 0 := by
    have eq : rational G R D = Lim.tau a b ^ (n-h) * ∑ i, emb a b (c i) * rational G R (P i) := by
      apply mul_left_cancel₀ hy
      rw [d,e]
      have tp : (Lim.tau a b)⁻¹ ^ h = Lim.tau a b ^ (n-h) * (Lim.tau a b)⁻¹ ^ n := by
        have nz : Lim.tau a b ≠ 0 := tau_ne _
        nth_rw 2 [show n=n-h+h by omega]
        rw [pow_add,← mul_assoc,inv_pow (Lim.tau a b) (n-h),mul_inv_cancel₀ (pow_ne_zero _ nz),one_mul]
      rw [tp]
      simp only [mul_sum]
      apply sum_congr rfl;intro i _
      linear_combination -Lim.tau a b ^ (n-h) * emb a b (c i) * p i
    rw [eq]
    have z : Red (∑ i, emb a b (c i) * rational G R (P i))
        (∑ i, c i * init G R (P i)) :=
      Red.sum fun i _ => (Red.const (c i)).mul (rational_red G R (P i))
    simpa [zero_pow (by omega : n-h ≠ 0),Lim.tau] using (eps_red.pow (n-h)).mul z
  have z := ((rational_red G R D).add red).eq_zero (CharTwo.add_self_eq_zero _)
  rw [add_zero] at z
  rw [M,fold_apply,← z]
  apply sum_congr rfl; intro p _
  apply sum_congr rfl; intro q _
  rw [v]
  simp [atPair];ring

variable {P : Coeff a b (a+1-j) (b+1-j)} {f : Vect a b (a+1-j) (b+1-j)}
  {G : B1 a b 1} {e g h : ℕ}

lemma primaryA (hn : Normalized a f P) (hf : f ∈ spaceA G j) (hj : 1 ≤ j) (ja : j ≤ a)
    (he : e < a+j) (hg : g < b+j) (hh : h < a) :
    M G (H_A P 0 * mono e g h b) = 0 := by
  obtain ⟨d,eq⟩ := mulA hf ja
  obtain ⟨c,hc⟩ := interpolate (yin (a:=a) (h:=b)) y_ne a
    (fun q => y q ^ g * (y q)⁻¹ ^ h)
  refine primary hh G (gridA P) _ _ (fun i : High b => mono e i.1.val a (b-i.2.val))
    (coeffA P 0) (∏ t : O b, emb a b (y t))
    (prod_ne_zero_iff.mpr fun t _ => (map_ne_zero_iff _ (emb a b).injective).mpr (y_ne t))
    (raw G labA f e g h) (fun i => raw G labA f e i.1.val (a+i.2.val)) c ?_ ?_ ?_
  · have eq' (i : High b) := eq ⟨e,he⟩ ⟨i.1.val,by omega⟩ ⟨a+i.2.val,by omega⟩
    simp only at eq'
    rw [eq ⟨e,he⟩ ⟨g,hg⟩ ⟨h,by omega⟩]
    simp only [eq',mul_sum]
    rw [sum_comm (γ:=High b)]
    apply sum_congr rfl;intro q _
    have z := congrArg (emb a b) (hc q)
    simp only [map_mul,map_pow,map_inv₀,map_sum] at z
    simp only [z,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro p _
    ring
  · simpa only [show b+h-b=h by omega] using rationalA G hn e g h b hh.le le_rfl
  intro i
  simpa only [show b+a-(b-i.2.val)=a+i.2.val by omega] using
    rationalA G hn e i.1.val a (b-i.2.val) le_rfl (by omega)
lemma primaryB (hn : Normalized b f P) (hf : f ∈ spaceB G j) (hj : 1 ≤ j) (jb : j ≤ b)
    (he : e < a+j) (hg : g < b+j) (hh : h < b) :
    M G (H_B P 0 * mono e g a h) = 0 := by
  obtain ⟨d,eq⟩ := mulB hf jb
  obtain ⟨c,hc⟩ := interpolate (xin (a:=a) (h:=b)) x_ne b
    (fun q => x q ^ e * (x q)⁻¹ ^ h)
  refine primary hh G (gridB P) _ _ (fun i : High a => mono i.1.val g (a-i.2.val) b)
    (coeffB P 0) (∏ t : O a, emb a b (x t))
    (prod_ne_zero_iff.mpr fun t _ => (map_ne_zero_iff _ (emb a b).injective).mpr (x_ne t))
    (raw G labB f e g h) (fun i => raw G labB f i.1.val g (b+i.2.val)) c ?_ ?_ ?_
  · have eq' (i : High a) := eq ⟨i.1.val,by omega⟩ ⟨g,hg⟩ ⟨b+i.2.val,by omega⟩
    simp only at eq'
    rw [eq ⟨e,he⟩ ⟨g,hg⟩ ⟨h,by omega⟩]
    simp only [eq',mul_sum]
    rw [sum_comm (γ:=High a)]
    apply sum_congr rfl;intro q _
    have z := congrArg (emb a b) (hc q)
    simp only [map_mul,map_pow,map_inv₀,map_sum] at z
    simp only [z,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro p _
    ring
  · simpa only [show a+h-a=h by omega] using rationalB G hn e g a h le_rfl hh.le
  intro i
  simpa only [show a+b-(a-i.2.val)=b+i.2.val by omega] using
    rationalB G hn i.1.val g (a-i.2.val) b (by omega) le_rfl
end
end Harborth.OddPairs
end

/-! ### LiftStep -/
section
namespace Harborth.OddPairs
open Harborth.OddGrid Harborth.OddGrid.Slot
open Harborth.OddGrid.Slot.Lim (diagA diagB topA topB inside S Tm labA labB
  evalA evalB moment reduced Normalized Vect Coeff raw emb tau Ext Index value)
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

open Polynomial
open Harborth.OddGrid.Slot.Lim (edgeA edgeB edgeA_xi edgeB_eta eval_edgeA eval_edgeB
  interpA interpB lowA lowB pureA pureB span_split)
variable {n : ℕ}
def RimA (a b j n : ℕ) : Pred := fun x y s t =>
  x ≤ a+1 ∧ y+j≤b ∧ s<a ∧ t<b ∧ (n ≤ j → s+1=a ∧ x+j ≤ a+1+n)

def InputA (a b j n : ℕ) : Pred := fun x y s t =>
  x ≤ a+1 ∧ y+j≤b ∧ s≤a ∧ t≤b ∧ (n ≤ j → ((t=b ∧ s<a ∧ x+j≤a) ∨ (s=a ∧ x+j≤a+n)))

def NextA (a b j n : ℕ) : Pred := fun x y s t =>
  x ≤ a+1 ∧ x+j ≤ a+1+n ∧ y+j ≤ b ∧ s ≤ a ∧ t ≤ b

lemma shiftRimA (ha : 2 ≤ a) (hn : n ≤ j) {D : Poly a b}
    (h : D ∈ span a b (fun x y s t => x+j≤a+n ∧ y+j≤b ∧ s=a ∧ t<b)) :
    ∃ C ∈ span a b (RimA a b j n), ∃ E ∈ span a b (kindA a b j (j-n)),
      D+C = xi*E := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,g,h,d,⟨he,hg,hs,hd⟩,rfl⟩ := h
    subst h
    refine ⟨mono (e+1) g (a-1) d,mono_mem (by unfold RimA;omega),
      mono e g (a-1) d,mono_mem (by unfold kindA;omega),?_⟩
    rw [show xi = (mono 1 0 0 0 : Poly a b) + mono 0 0 1 0 by simp [xi,mono],
      add_mul,mono_mul,mono_mul]
    simp only [zero_add,show 1+(a-1)=a by omega,add_comm 1 e]
    rw [add_comm]

  | zero => exact ⟨0,Submodule.zero_mem _,0,Submodule.zero_mem _,by simp⟩
  | add x y _ _ i k =>
    obtain ⟨A,hA,E,hE,e⟩ := i
    obtain ⟨B,hB,F,hF,f⟩ := k
    exact ⟨_,Submodule.add_mem _ hA hB,_,Submodule.add_mem _ hE hF,
      by rw [mul_add,← e,← f];ring⟩
  | smul r _ _ i =>
    obtain ⟨A,hA,E,hE,e⟩ := i
    exact ⟨_,Submodule.smul_mem _ r hA,_,Submodule.smul_mem _ r hE,
      by rw [← smul_add,e,mul_smul_comm]⟩

lemma stepA (ha : 2 ≤ a) (hj : 1 ≤ j) (ja : j ≤ a) (div : DivideA a b)
    {D : Poly a b} (h : D ∈ span a b (InputA a b j n))
    (z : ∀ p q, (edgeA p q D).coeff b = 0) :
    ∃ C ∈ span a b (RimA a b j n), (∀ p q, edgeA p q D = edgeA p q C) ∧
      (n ≤ j → ∃ E ∈ span a b (kindA a b j (j-n)), D+C = xi*E) := by
  obtain ⟨A,hA,B,hB,rfl⟩ := span_split (P:=fun x y s t => InputA a b j n x y s t ∧ t=b)
    (Q:=fun x y s t => InputA a b j n x y s t ∧ t<b)
    (span_mono (by unfold InputA;intros;omega) h)
  have ez (p : O a) (q : O b) : edgeA p q A = 0 := by
    have k := z p q
    rw [map_add,coeff_add,lowA (span_mono (fun _ _ _ _ h => h.2) hB),add_zero] at k
    rw [pureA (span_mono (fun _ _ _ _ h => h.2) hA),k,map_zero,zero_mul]
  by_cases hn : n ≤ j
  · have hm : A ∈ span a b (fun x y s t => y+j≤b ∧ t=b ∧
        ((s<a ∧ x+j≤a) ∨ (s=a ∧ x≤a))) := by
      refine span_mono ?_ hA
      unfold InputA;intro x y s t h
      have h' := h.1.2.2.2.2 hn
      omega
    obtain ⟨U,hU,eu⟩ := div j hj ja A hm (by intro p q t;rw [eval_edgeA,ez,eval_zero])
    obtain ⟨C,hC,E,hE,e⟩ := shiftRimA ha hn (D:=B) (span_mono (by
      unfold InputA;intro x y s t h
      have h' := h.1.2.2.2.2 hn
      omega) hB)
    refine ⟨C,hC,?_,fun _ => ⟨U+E,Submodule.add_mem _ (span_mono ?_ hU) hE,?_⟩⟩
    · intro p q
      rw [map_add,ez,zero_add]
      apply CharTwo.add_eq_zero.mp
      rw [← map_add,e,map_mul,edgeA_xi,zero_mul]
    · unfold kindA;intros;omega
    rw [add_assoc,e,eu,mul_add]
  obtain ⟨C,hC,e⟩ := interpA (j:=j-1) ha (D:=B) (span_mono (by unfold InputA;intros;omega) hB)
  exact ⟨C,span_mono (by unfold RimA;intros;omega) hC,
    fun p q => by rw [map_add,ez,zero_add,e],fun l => (hn l).elim⟩
def RimB (a b j n : ℕ) : Pred := fun x y s t =>
  y ≤ b+1 ∧ x+j≤a ∧ t<b ∧ s<a ∧ (n ≤ j → t+1=b ∧ y+j ≤ b+1+n)

def InputB (a b j n : ℕ) : Pred := fun x y s t =>
  y ≤ b+1 ∧ x+j≤a ∧ t≤b ∧ s≤a ∧ (n ≤ j → ((s=a ∧ t<b ∧ y+j≤b) ∨ (t=b ∧ y+j≤b+n)))

def NextB (a b j n : ℕ) : Pred := fun x y s t =>
  y ≤ b+1 ∧ y+j ≤ b+1+n ∧ x+j ≤ a ∧ t ≤ b ∧ s ≤ a

lemma shiftRimB (hb : 2 ≤ b) (hn : n ≤ j) {D : Poly a b}
    (h : D ∈ span a b (fun x y s t => y+j≤b+n ∧ x+j≤a ∧ t=b ∧ s<a)) :
    ∃ C ∈ span a b (RimB a b j n), ∃ E ∈ span a b (kindB a b j (j-n)),
      D+C = eta*E := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,g,h,d,⟨he,hg,hd,hs⟩,rfl⟩ := h
    subst d
    refine ⟨mono e (g+1) h (b-1),mono_mem (by unfold RimB;omega),
      mono e g h (b-1),mono_mem (by unfold kindB;omega),?_⟩
    rw [show eta = (mono 0 1 0 0 : Poly a b) + mono 0 0 0 1 by simp [Slot.eta,mono],
      add_mul,mono_mul,mono_mul]
    simp only [zero_add,show 1+(b-1)=b by omega,add_comm 1 g]
    rw [add_comm]

  | zero => exact ⟨0,Submodule.zero_mem _,0,Submodule.zero_mem _,by simp⟩
  | add y x _ _ i k =>
    obtain ⟨A,hU1,E,hE,e⟩ := i
    obtain ⟨B,hB,F,hF,f⟩ := k
    exact ⟨_,Submodule.add_mem _ hU1 hB,_,Submodule.add_mem _ hE hF,
      by rw [mul_add,← e,← f];ring⟩
  | smul r _ _ i =>
    obtain ⟨A,hU1,E,hE,e⟩ := i
    exact ⟨_,Submodule.smul_mem _ r hU1,_,Submodule.smul_mem _ r hE,
      by rw [← smul_add,e,mul_smul_comm]⟩

lemma stepB (hb : 2 ≤ b) (hj : 1 ≤ j) (jb : j ≤ b) (div : DivideB a b)
    {D : Poly a b} (h : D ∈ span a b (InputB a b j n))
    (z : ∀ p q, (edgeB p q D).coeff a = 0) :
    ∃ C ∈ span a b (RimB a b j n), (∀ p q, edgeB p q D = edgeB p q C) ∧
      (n ≤ j → ∃ E ∈ span a b (kindB a b j (j-n)), D+C = eta*E) := by
  obtain ⟨A,hU1,B,hB,rfl⟩ := span_split (P:=fun x y s t => InputB a b j n x y s t ∧ s=a)
    (Q:=fun x y s t => InputB a b j n x y s t ∧ s<a)
    (span_mono (by unfold InputB;intros;omega) h)
  have ez (p : O a) (q : O b) : edgeB p q A = 0 := by
    have k := z p q
    rw [map_add,coeff_add,lowB (span_mono (fun _ _ _ _ h => h.2) hB),add_zero] at k
    rw [pureB (span_mono (fun _ _ _ _ h => h.2) hU1),k,map_zero,zero_mul]
  by_cases hn : n ≤ j
  · have hm : A ∈ span a b (fun x y s t => x+j≤a ∧ s=a ∧
        ((t<b ∧ y+j≤b) ∨ (t=b ∧ y≤b))) := by
      refine span_mono ?_ hU1
      unfold InputB;intro x y s t h
      have h' := h.1.2.2.2.2 hn
      omega
    obtain ⟨U,hU,eu⟩ := div j hj jb A hm (by intro p q s;rw [eval_edgeB,ez,eval_zero])
    obtain ⟨C,hC,E,hE,e⟩ := shiftRimB hb hn (D:=B) (span_mono (by
      unfold InputB;intro x y s t h
      have h' := h.1.2.2.2.2 hn
      omega) hB)
    refine ⟨C,hC,?_,fun _ => ⟨U+E,Submodule.add_mem _ (span_mono ?_ hU) hE,?_⟩⟩
    · intro p q
      rw [map_add,ez,zero_add]
      apply CharTwo.add_eq_zero.mp
      rw [← map_add,e,map_mul,edgeB_eta,zero_mul]
    · unfold kindB;intros;omega
    rw [add_assoc,e,eu,mul_add]
  obtain ⟨C,hC,e⟩ := interpB (j:=j-1) hb (D:=B) (span_mono (by unfold InputB;intros;omega) hB)
  exact ⟨C,span_mono (by unfold RimB;intros;omega) hC,
    fun p q => by rw [map_add,ez,zero_add,e],fun l => (hn l).elim⟩
end
end Harborth.OddPairs
end
