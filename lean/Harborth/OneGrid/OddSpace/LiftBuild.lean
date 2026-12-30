import Harborth.OneGrid.OddSpace.LiftFrac
import Harborth.OneGrid.Systems.Mask
import Harborth.OddGrid.TransferDivide
import Harborth.OneGrid.OddSpace.Zero

/-!
# One grid: the first space for an odd grid: LiftBuild
Paper: Section `sec:W1`, Proposition `prop:W1`.
Parts: CorrectionInterpolate, CorrectionTests, CorrectionMixed, CorrectionShape, LiftGrid, LiftDual,
LiftGridB, LiftDualB, LiftExtract, LiftGoal, LiftEdge, LiftEdgeB, .... Last result: `coeffB`.
-/

/-! ### CorrectionInterpolate -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1200000

open Matrix Module LinearMap

theorem powers {Z : Type} [Field Z] {u : O a → Z} (hu : Function.Injective u)
    (n : ℕ) : ∃ c : O a → Z, ∀ p, u p ^ n = ∑ i, c i * u p ^ i.val := by
  let W : Matrix (O a) (O a) Z := Matrix.of fun p i => u p ^ i.val
  have inj : Function.Injective Wᵀ.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hu
    intro j
    have e := congrFun hf j
    simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply,W,of_apply,Pi.zero_apply] at e
    rw [← e]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have full : LinearMap.range W.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change W.rank = _
    rw [← rank_transpose,Matrix.rank,finrank_range_of_inj inj]
  obtain ⟨c,hc⟩ := LinearMap.range_eq_top.mp full (fun p => u p ^ n)
  refine ⟨c,fun p => ?_⟩
  have e := congrFun hc p
  rw [← show W.mulVecLin c p = u p ^ n from e]
  simp only [mulVecLin_apply,mulVec,dotProduct,W,of_apply]
  apply sum_congr rfl;intro i _; exact mul_comm _ _

end
end Harborth.OddGrid.Slot.Lim
end

/-! ### CorrectionTests -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1200000

theorem PosA.top (z : PosA G j T) : T.r j = T.e j := by
  rw [T.recurs j,z.high _ (by omega),mul_zero,add_zero]

theorem PosB.top (z : PosB G j T) : T.r j = T.e j := by
  rw [T.recurs j,z.high _ (by omega),mul_zero,add_zero]

end
end Harborth.OddGrid.Slot.Lim
end

/-! ### CorrectionMixed -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1200000

theorem rotate (L : Poly a b) (N U D V : ℕ → Poly a b) (m : ℕ)
    (start : U 0 = N 0) (step : ∀ m, U (m+1) = N (m+1) + v * U m)
    (step' : ∀ n, V (n+1) = D (n+1) + v * V n)
    (left : ∀ i n, M G (U i * (L * D n)) = 0)
    (right : ∀ i ≤ m, ∀ n, M G (V n * (L * N i)) = 0) :
    ∀ n, M G (U m * (L * V n)) = 0 := by
  induction m with
  | zero =>
    intro n
    rw [start,← right 0 le_rfl n];congr 1;ring
  | succ m ih =>
    intro n
    have f := ih (fun i hi => right i (by omega)) (n+1)
    rw [step',mul_add,mul_add,map_add,left,zero_add] at f
    rw [step,add_mul,map_add]
    rw [show M G (v * U m * (L * V n)) = 0 by rw [← f];congr 1;ring,add_zero]
    rw [← right (m+1) le_rfl n];congr 1;ring

theorem PosA.wide (z : PosA G j T)
    (E : Poly a b) (he : E ∈ span a b (fun x y s t => x < a+j ∧ y < b+j ∧ s ≤ a ∧ t < b)) :
    M G (wz * T.r 0 * E) = 0 := by
  have mem : eta * E ∈ span a b (boxA a b j) := by
    rw [show (eta : Poly a b) = mono 0 1 0 0 + mono 0 0 0 1 by simp [eta,mono],add_mul]
    exact Submodule.add_mem _ (mono_span _ _ _ _ he (by unfold boxA;intros;omega))
      (mono_span _ _ _ _ he (by unfold boxA;intros;omega))
  have v := z.test (j-0) _ mem (by intro p q r; simp [atPair,eta,CharTwo.add_self_eq_zero])
  rw [z.tail 0 (by omega)] at v
  rw [← v];congr 1;change (xi * eta) * _ * _ = _;ring

theorem PosB.wide (z : PosB G j T)
    (E : Poly a b) (he : E ∈ span a b (fun x y s t => x < a+j ∧ y < b+j ∧ s < a ∧ t ≤ b)) :
    M G (wz * T.r 0 * E) = 0 := by
  have mem : xi * E ∈ span a b (boxB a b j) := by
    rw [show (xi : Poly a b) = mono 1 0 0 0 + mono 0 0 1 0 by simp [xi,mono],add_mul]
    exact Submodule.add_mem _ (mono_span _ _ _ _ he (by unfold boxB;intros;omega))
      (mono_span _ _ _ _ he (by unfold boxB;intros;omega))
  have v := z.test (j-0) _ mem (by intro p q r; simp [atPair,xi,CharTwo.add_self_eq_zero])
  rw [z.tail 0 (by omega)] at v
  rw [← v];congr 1;change (xi * eta) * _ * _ = _;ring

theorem PosA.mixed (z : PosA G j S) (w : PosB G k T)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hg : g ≤ i-1) (hh : h ≤ i) :
    M G (wz * mono g h 0 0 * S.r i * T.r 0) = 0 := by
  let L : Poly a b := mono g h 0 0
  by_cases hi : j < i
  · rw [z.high _ hi];simp
  by_cases ep : i = j
  · subst i
    have u := w.wide (L * S.e j) (mono_span _ _ _ _ (z.kind j) (by unfold kindA;intros;omega))
    rw [z.top,← u];congr 1;unfold L;ring
  have left (m n) : M G (z.U m * (L * w.N n)) = 0 := by
    apply z.test
    · exact mono_span _ _ _ _ (w.bounds n) (by unfold boxA;intros;omega)
    intro p q r
    rw [at_mul,w.diag n, mul_zero]
  have right (m) (hm : m ≤ j-i) (n) : M G (w.U n * (L * z.N m)) = 0 := by
    apply w.test
    · exact mono_span _ _ _ _ (z.bounds m) (by unfold boxB;intros;omega)
    intro p q r
    rw [at_mul,z.diag m,mul_zero]
  have eq := rotate L z.N z.U w.N w.U (j-i) z.start z.step w.step left right (k-0)
  rw [z.tail _ (by omega),w.tail 0 (by omega)] at eq
  rw [← eq];congr 1;unfold L;change xi * eta * _ * _ * _ = _;ring

theorem PosB.mixed (z : PosB G j S) (w : PosA G k T)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hg : g ≤ i-1) (hh : h ≤ i) :
    M G (wz * mono h g 0 0 * S.r i * T.r 0) = 0 := by
  let L : Poly a b := mono h g 0 0
  by_cases hi : j < i
  · rw [z.high _ hi];simp
  by_cases ep : i = j
  · subst i
    have u := w.wide (L * S.e j) (mono_span _ _ _ _ (z.kind j) (by unfold kindB;intros;omega))
    rw [z.top,← u];congr 1;unfold L;ring
  have left (m n) : M G (z.U m * (L * w.N n)) = 0 := by
    apply z.test
    · exact mono_span _ _ _ _ (w.bounds n) (by unfold boxB;intros;omega)
    intro p q r
    rw [at_mul,w.diag n, mul_zero]
  have right (m) (hm : m ≤ j-i) (n) : M G (w.U n * (L * z.N m)) = 0 := by
    apply w.test
    · exact mono_span _ _ _ _ (z.bounds m) (by unfold boxA;intros;omega)
    intro p q r
    rw [at_mul,z.diag m,mul_zero]
  have eq := rotate L z.N z.U w.N w.U (j-i) z.start z.step w.step left right (k-0)
  rw [z.tail _ (by omega),w.tail 0 (by omega)] at eq
  rw [← eq];congr 1;unfold L;change xi * eta * _ * _ * _ = _;ring

end
end Harborth.OddGrid.Slot.Lim
end

/-! ### CorrectionShape -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1200000

variable {A B : Submodule (K a b) (Poly a b)}

theorem PosA.shape (z : PosA G j S) (hj : 1 ≤ j) (i : ℕ) :
    (fixA a b S).e i ∈ span a b (shapeA a b i) := by
  by_cases hi : i = 0
  · subst i
    have e : S.e 0 + deltaA a b S ∈ span a b (fun x y s t => ¬cutPosA a b x y s t) :=
      (separate_head (S.e 0) (cutPosA a b)).choose_spec.2
    have k : S.e 0 + deltaA a b S ∈ span a b
        (fun x y s t => kindA a b j 0 x y s t ∨ cutPosA a b x y s t) :=
      Submodule.add_mem _ (span_mono (by intros;left;assumption) (z.kind 0))
        (span_mono (by intros;right;assumption) (deltaA_mem S))
    exact span_mono (by unfold kindA cutPosA shapeA;intros;omega) (span_both k e)
  rw [fixA_e _ _ (by omega)]
  by_cases ij : j < i
  · have h := S.recurs i
    rw [z.high _ ij,z.high _ (by omega),mul_zero,add_zero] at h
    rw [←h];exact Submodule.zero_mem _
  exact span_mono (by unfold kindA shapeA;intros;omega) (z.kind i)

theorem GenA.dim (z : ZeroSpaces G A B) (hs : GenA G A S) (i : ℕ) :
    S.e i ∈ span a b (shapeA a b i) := by
  induction hs with
  | nil => exact Submodule.zero_mem _
  | head hp =>
    simp only [addHead,nilTail,Pi.zero_apply,zero_add]
    split
    · exact span_mono (by unfold shapeA; intros; omega) (z.dimA hp)
    exact Submodule.zero_mem _
  | center hp =>
    simp only [addHead,nilTail,Pi.zero_apply,zero_add]
    split
    · exact span_mono (by unfold shapeA; intros; omega) hp
    exact Submodule.zero_mem _
  | pos hj w => exact w.shape hj i
  | add _ _ u v => exact Submodule.add_mem _ u v
  | scale c _ u => exact Submodule.smul_mem _ c u

theorem PosB.shape (z : PosB G j S) (hj : 1 ≤ j) (i : ℕ) :
    (fixB a b S).e i ∈ span a b (shapeB a b i) := by
  by_cases hi : i = 0
  · subst i
    have e : S.e 0 + deltaB a b S ∈ span a b (fun x y s t => ¬cutPosB a b x y s t) :=
      (separate_head (S.e 0) (cutPosB a b)).choose_spec.2
    have k : S.e 0 + deltaB a b S ∈ span a b
        (fun x y s t => kindB a b j 0 x y s t ∨ cutPosB a b x y s t) :=
      Submodule.add_mem _ (span_mono (by intros;left;assumption) (z.kind 0))
        (span_mono (by intros;right;assumption) (deltaB_mem S))
    exact span_mono (by unfold kindB cutPosB shapeB;intros;omega) (span_both k e)
  rw [fixB_e _ _ (by omega)]
  by_cases ij : j < i
  · have h := S.recurs i
    rw [z.high _ ij,z.high _ (by omega),mul_zero,add_zero] at h
    rw [←h];exact Submodule.zero_mem _
  exact span_mono (by unfold kindB shapeB;intros;omega) (z.kind i)

theorem GenB.dim (z : ZeroSpaces G A B) (hs : GenB G B S) (i : ℕ) :
    S.e i ∈ span a b (shapeB a b i) := by
  induction hs with
  | nil => exact Submodule.zero_mem _
  | head hp =>
    simp only [addHead,nilTail,Pi.zero_apply,zero_add]
    split
    · exact span_mono (by unfold shapeB; intros; omega) (z.dimB hp)
    exact Submodule.zero_mem _
  
  | pos hj w => exact w.shape hj i
  | add _ _ u v => exact Submodule.add_mem _ u v
  | scale c _ u => exact Submodule.smul_mem _ c u

end
end Harborth.OddGrid.Slot.Lim
end

/-! ### LiftGrid -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

abbrev Coeff (a b l m : ℕ) := Index a b l m → Polynomial (K a b)
def S (a k : ℕ) := min k a
def Tm (a b k : ℕ) := b-(k-a)
def tau (a b : ℕ) := eps (K a b)
def Normalized (n : ℕ) (f : Vect a b l m) (P : Coeff a b l m) :=
  ∀ i, inc (P i) = tau a b ^ S n i.2.2.val * f i

def gridA (P : Coeff a b l m) (p q : Grid a b) :=
  ∑ i, P i * Polynomial.C (atPair p q (mono i.1.val i.2.1.val
    (S a i.2.2.val) (Tm a b i.2.2.val)))

def rational (G : B1 a b 1) (R : Grid a b → Grid a b → Polynomial (K a b))
    (D : Poly a b) :=
  ∑ p, ∑ q, emb a b (wt p * wt q * spoke G p q * atPair p q D) *
    inc (R p q) * (1 + tau a b * emb a b (x q.1) * emb a b (y q.2))⁻¹

lemma sep (x y : K a b) (hy : y ≠ 0) :
    1 + tau a b * emb a b x * emb a b y ≠ 0 := by
  intro e
  have h := (CharTwo.add_eq_zero.mp e).symm
  apply apart_eps hy (x:=x)
  change tau a b * emb a b x = (emb a b y)⁻¹
  apply mul_right_cancel₀ ((map_ne_zero_iff _ (emb a b).injective).mpr hy)
  rwa [inv_mul_cancel₀ ((map_ne_zero_iff _ (emb a b).injective).mpr hy)]

lemma inc_emb (x : K a b) : inc (Polynomial.C x) = emb a b x := rfl

variable {P : Coeff a b l m} {f : Vect a b l m} (G : B1 a b 1)

lemma spoke_mask (p q : Grid a b) : spoke G p q =
    mask G 0 p.1 p.2 (.inl q.1) + mask G 0 p.1 p.2 (.inr q.2) := rfl

lemma pointA (hn : Normalized a f P) (e g h d : ℕ) (ha : h ≤ a) (db : d ≤ b)
    (p : O a) (q : O b) (i : Index a b l m) :
    (∏ t : O b, emb a b (y t)) * (∑ s : O a, ∑ t : O b,
      emb a b (wt (p,q) * wt (s,t) * spoke G (p,q) (s,t) *
        atPair (p,q) (s,t) (mono e g h d)) *
      inc (P i * Polynomial.C (atPair (p,q) (s,t) (mono i.1.val i.2.1.val
        (S a i.2.2.val) (Tm a b i.2.2.val)))) *
      (1 + tau a b * emb a b (x s) * emb a b (y t))⁻¹) =
    tau a b ^ (2*a) * (tau a b)⁻¹ ^ h * (∑ r : T a b, emb a b (base G r p q e g) *
      (weight labA r * labA r ^ (b+h-d) *
        (f i * emb a b (x p) ^ i.1.val * emb a b (y q) ^ i.2.1.val * labA r ^ i.2.2.val))) := by
  let C : T a b → Ext a b := fun r => emb a b (mask G 0 p q r)
  let A := emb a b (wt (p,q) * x p ^ e * y q ^ g * x p ^ i.1.val * y q ^ i.2.1.val) * f i
  have z := congrArg (A * ·) (collapse (emb a b ∘ y) (emb a b ∘ x) (tau a b) C
    ((emb a b).injective.comp xin) ((emb a b).injective.comp yin) (tau_ne _)
    (fun p => (map_ne_zero_iff _ (emb a b).injective).mpr (x_ne p))
    (fun q => (map_ne_zero_iff _ (emb a b).injective).mpr (y_ne q))
    (fun p q => sep _ _ (y_ne q))
    (S a i.2.2.val) (Tm a b i.2.2.val) i.2.2.val h d
    (by unfold S Tm;omega) (by unfold S;omega) (by unfold Tm;omega) ha db)
  convert z using 1
  · simp only [mul_sum]
    apply sum_congr rfl;intro s _
    apply sum_congr rfl;intro t _
    simp only [spoke_mask,at_mono,map_mul,inc_emb,hn i,map_add,map_pow,A,wt,C,weight,
      map_prod,map_inv₀,Function.comp_apply,pow_add]
    ring
  simp only [mul_sum]
  apply sum_congr rfl;intro r _
  change _ = A * (_ * (C r * (weight labA r * labA r ^ _ * labA r ^ _)))
  simp only [A,C,wt,base,map_mul,map_pow]
  ring
lemma rationalA (hn : Normalized a f P) (e g h d : ℕ) (ha : h ≤ a) (db : d ≤ b) :
    (∏ t : O b, emb a b (y t)) * rational G (gridA P) (mono e g h d) =
    tau a b ^ (2*a) * (tau a b)⁻¹ ^ h * raw G labA f e g (b+h-d) := by
  simp only [rational,raw,gridA,value,Fintype.sum_prod_type (α₁:=O a) (α₂:=O b),map_sum,mul_sum,sum_mul]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  simp_rw [sum_comm (s:=univ) (t:=(univ : Finset (Index a b l m)))]
  apply sum_congr rfl;intro i _
  simpa only [mul_sum] using pointA G hn e g h d ha db p q i
end
end Harborth.OddGrid.Slot.Lim
end

/-! ### LiftDual -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

theorem dual {Z : Type} [Field Z] {u : O a → Z} (hu : Function.Injective u)
    (h : m ≤ 2*a+1) (d : Fin m → Z) :
    ∃ c : O a → Z, ∀ i : Fin m, d i = ∑ p, u p ^ i.val * c p := by
  let D : Matrix (O a) (O a) Z := Matrix.of fun i p => u p ^ i.val
  have inj : Function.Injective D.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hu
    intro i
    simp_rw [mul_comm (f _)]
    exact congrFun hf i
  let e : O a → Z := fun i => if hi : i.val < m then d ⟨i.val,hi⟩ else 0
  obtain ⟨c,hc⟩ := LinearMap.surjective_of_injective inj e
  refine ⟨c,fun i => ?_⟩
  have he : d i = e ⟨i.val,by omega⟩ := by simp [e]
  rw [he,← hc]
  rfl

variable {P : Coeff a b (a+1-j) (b-j)} {f : Vect a b (a+1-j) (b-j)} {G : B1 a b 1}
lemma mulA (hf : f ∈ spaceA G j) (hj : j ≤ a) :
    ∃ c : O b → O a → Ext a b, ∀ (e : Fin (a+j)) (g : Fin (b+1+j)) (h : Fin (a+b+1)),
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

lemma pow_adjust {Z : Type} [Field Z] (u v : Z) (nu : u ≠ 0)
    (h d : ℕ) (db : d ≤ b) :
    v⁻¹ ^ h * u⁻¹ ^ (b+h-d) = u ^ d * (v*u)⁻¹ ^ h * u⁻¹ ^ b := by
  rw [mul_inv,mul_pow,inv_pow u,inv_pow u,inv_pow u]
  field_simp
  rw [mul_assoc,mul_assoc _ (u^(b+h-d)),← pow_add,← pow_add,show h+b=b+h-d+d by omega]

lemma ratA (hn : Normalized a f P) (hf : f ∈ spaceA G j) (hj : j ≤ a)
    (D : Poly a b) (hD : D ∈ span a b (boxA a b j)) (hd : diagB D) :
    rational G (gridA P) D = 0 := by
  obtain ⟨c,hc⟩ := mulA hf hj
  choose w hw using fun q : O b => dual ((emb a b).injective.comp xin)
    (m:=a+1) (by omega) (fun i => (tau a b * emb a b (y q))⁻¹ ^ i.val)
  let R := ∏ t : O b, emb a b (y t)
  have hz : R ≠ 0 := prod_ne_zero_iff.mpr fun t _ =>
    (map_ne_zero_iff _ (emb a b).injective).mpr (y_ne t)
  suffices he : R * rational G (gridA P) D =
      tau a b ^ (2*a) * ∑ q, ∑ p, ∑ s,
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
    have hw' : (tau a b * emb a b (y q))⁻¹ ^ h =
        ∑ s : O a, emb a b (x s) ^ h * w q s := hw q ⟨h,by omega⟩
    simp only [at_mono,map_mul,map_pow]
    calc
      _ = tau a b ^ (2*a) * emb a b (x p) ^ e * emb a b (y q) ^ g * c q p *
          ((tau a b)⁻¹ ^ h * (emb a b (y q))⁻¹ ^ (b+h-d)) := by ring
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
end
end Harborth.OddGrid.Slot.Lim
end

/-! ### LiftGridB -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

def gridB (P : Coeff a b l m) (p q : Grid a b) :=
  ∑ i, P i * Polynomial.C (atPair p q (mono i.1.val i.2.1.val
    (Tm b a i.2.2.val) (S b i.2.2.val)))

variable {P : Coeff a b l m} {f : Vect a b l m} (G : B1 a b 1)
lemma pointB (hn : Normalized b f P) (e g h d : ℕ) (ha : h ≤ a) (db : d ≤ b)
    (p : O a) (q : O b) (i : Index a b l m) :
    (∏ s : O a, emb a b (x s)) * (∑ s : O a, ∑ t : O b,
      emb a b (wt (p,q) * wt (s,t) * spoke G (p,q) (s,t) *
        atPair (p,q) (s,t) (mono e g h d)) *
      inc (P i * Polynomial.C (atPair (p,q) (s,t) (mono i.1.val i.2.1.val
        (Tm b a i.2.2.val) (S b i.2.2.val)))) *
      (1 + tau a b * emb a b (x s) * emb a b (y t))⁻¹) =
    tau a b ^ (2*b) * (tau a b)⁻¹ ^ d * (∑ r : T a b, emb a b (base G r p q e g) *
      (weight labB r * labB r ^ (a+d-h) *
        (f i * emb a b (x p) ^ i.1.val * emb a b (y q) ^ i.2.1.val * labB r ^ i.2.2.val))) := by
  let C : T b a → Ext a b := fun r => emb a b (mask G 0 p q r.swap)
  let A := emb a b (wt (p,q) * x p ^ e * y q ^ g * x p ^ i.1.val * y q ^ i.2.1.val) * f i
  have z := congrArg (A * ·) (collapse (emb a b ∘ x) (emb a b ∘ y) (tau a b) C
    ((emb a b).injective.comp yin) ((emb a b).injective.comp xin) (tau_ne _)
    (fun p => (map_ne_zero_iff _ (emb a b).injective).mpr (y_ne p))
    (fun q => (map_ne_zero_iff _ (emb a b).injective).mpr (x_ne q))
    (fun p q => sep _ _ (x_ne q))
    (S b i.2.2.val) (Tm b a i.2.2.val) i.2.2.val d h
    (by unfold S Tm;omega) (by unfold S;omega) (by unfold Tm;omega) db ha)
  convert z using 1
  · rw [sum_comm]
    simp only [mul_sum]
    apply sum_congr rfl;intro s _
    apply sum_congr rfl;intro t _
    simp only [spoke_mask,at_mono,map_mul,inc_emb,hn i,map_add,map_pow,A,wt,C,weight,
      map_prod,map_inv₀,Function.comp_apply,pow_add,Sum.elim_inl,Sum.elim_inr,Sum.swap,mul_right_comm (tau a b) (emb a b (y s))]
    ring
  rw [← (Equiv.sumComm (O b) (O a)).sum_comp]
  simp only [mul_sum,Equiv.sumComm_apply,weight_swap]
  apply sum_congr rfl;intro r _
  have eq : labB (a:=a) (b:=b) r.swap = special (emb a b ∘ y) (emb a b ∘ x) (tau a b) r := by cases r <;> rfl
  rw [eq]
  unfold tau
  simp only [A,C,wt,base,map_mul,map_pow]
  ring
lemma rationalB (hn : Normalized b f P) (e g h d : ℕ) (ha : h ≤ a) (db : d ≤ b) :
    (∏ s : O a, emb a b (x s)) * rational G (gridB P) (mono e g h d) =
    tau a b ^ (2*b) * (tau a b)⁻¹ ^ d * raw G labB f e g (a+d-h) := by
  simp only [rational,raw,gridB,value,Fintype.sum_prod_type (α₁:=O a) (α₂:=O b),map_sum,mul_sum,sum_mul]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  simp_rw [sum_comm (s:=univ) (t:=(univ : Finset (Index a b l m)))]
  apply sum_congr rfl;intro i _
  simpa only [mul_sum] using pointB G hn e g h d ha db p q i
end
end Harborth.OddGrid.Slot.Lim
end

/-! ### LiftDualB -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

variable {P : Coeff a b (a-j) (b+1-j)} {f : Vect a b (a-j) (b+1-j)} {G : B1 a b 1}
lemma mulB (hf : f ∈ spaceB G j) (hj : j ≤ b) :
    ∃ c : O a → O b → Ext a b, ∀ (e : Fin (a+1+j)) (g : Fin (b+j)) (h : Fin (a+b+1)),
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
    (D : Poly a b) (hD : D ∈ span a b (boxB a b j)) (hd : diagA D) :
    rational G (gridB P) D = 0 := by
  obtain ⟨c,hc⟩ := mulB hf hj
  choose w hw using fun q : O a => dual ((emb a b).injective.comp yin)
    (m:=b+1) (by omega) (fun i => (tau a b * emb a b (x q))⁻¹ ^ i.val)
  let R := ∏ t : O a, emb a b (x t)
  have hz : R ≠ 0 := prod_ne_zero_iff.mpr fun t _ =>
    (map_ne_zero_iff _ (emb a b).injective).mpr (x_ne t)
  suffices he : R * rational G (gridB P) D =
      tau a b ^ (2*b) * ∑ q, ∑ p, ∑ s,
        emb a b (atPair (q,p) (q,s) D) * c q p * w q s * (emb a b (x q))⁻¹ ^ a by
    apply mul_left_cancel₀ hz
    rw [he]
    simp [hd _ _ _]
  clear hd
  induction hD using Submodule.span_induction with
  | mem z h =>
    obtain ⟨e,g,h,d,⟨hg,he,db,ha⟩,rfl⟩ := h
    unfold R
    rw [rationalB G hn e g h d ha db,
      hc ⟨e,by omega⟩ ⟨g,hg⟩ ⟨a+d-h,by omega⟩]
    simp only [mul_sum]
    apply sum_congr rfl;intro q _
    apply sum_congr rfl;intro p _
    have hw' : (tau a b * emb a b (x q))⁻¹ ^ d =
        ∑ s : O b, emb a b (y s) ^ d * w q s := hw q ⟨d,by omega⟩
    simp only [at_mono,map_mul,map_pow]
    calc
      _ = tau a b ^ (2*b) * emb a b (y p) ^ g * emb a b (x q) ^ e * c q p *
          ((tau a b)⁻¹ ^ d * (emb a b (x q))⁻¹ ^ (a+d-h)) := by ring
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
end Harborth.OddGrid.Slot.Lim
end

/-! ### LiftExtract -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

open Polynomial
abbrev GridPoly (a b : ℕ) := Grid a b → Grid a b → Polynomial (K a b)

def peel (R : GridPoly a b) : GridPoly a b := fun p q =>
  divX (R p q) + C (x q.1 * y q.2 * (R p q).coeff 0)

variable {G : B1 a b 1} {D : Poly a b} {R : GridPoly a b}

def init (G : B1 a b 1) (R : GridPoly a b) (D : Poly a b) :=
  ∑ p, ∑ q, wt p * wt q * spoke G p q * atPair p q D * (R p q).coeff 0

theorem init_zero (h : rational G R D = 0) : init G R D = 0 := by
  refine Red.eq_zero ?_ h
  apply Red.sum; intro p _
  apply Red.sum; intro q _
  simpa only [coeff_zero_eq_eval_zero,mul_one,tau] using
    (((Red.const (wt p * wt q * spoke G p q * atPair p q D)).mul (Red.poly (R p q))).mul
      (cutoff_red (x q.1) (y q.2)))

lemma peel_frac (u v : K a b) (P : Polynomial (K a b)) :
    tau a b * inc (divX P + C (u*v*P.coeff 0)) *
      (1 + tau a b * emb a b u * emb a b v)⁻¹ =
    inc P * (1 + tau a b * emb a b u * emb a b v)⁻¹ + emb a b (P.coeff 0) := by
  have nz : 1 + tau a b * emb a b u * emb a b v ≠ 0 := by
    apply (Red.one.add ((eps_red.mul (Red.const u)).mul (Red.const v))).ne_zero
    simp
  have e : tau a b * inc (divX P) + emb a b (P.coeff 0) = inc P := by
    simpa only [map_add,map_mul,tau,eps,inc_emb] using congrArg inc (X_mul_divX_add P)
  rw [map_add,inc_emb,map_mul,map_mul,← e]
  field_simp
  ring_nf
  simp [show (2 : Ext a b) = 0 by exact CharP.cast_eq_zero _ 2]

theorem peel_zero (h : rational G R D = 0) : rational G (peel R) D = 0 := by
  apply mul_left_cancel₀ (tau_ne (K a b))
  change tau a b * _ = _
  rw [mul_zero,← add_zero (0 : Ext a b)]
  nth_rw 1 [← h]
  rw [← map_zero (emb a b),← init_zero h]
  simp only [rational,init,map_sum,map_mul,peel,mul_sum,← sum_add_distrib]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  have z := peel_frac (x q.1) (y q.2) (R p q)
  simp only [map_mul] at z
  linear_combination emb a b (wt p) * emb a b (wt q) * emb a b (spoke G p q) *
    emb a b (atPair p q D) * z

def convolution (H : ℕ → Poly a b) : ℕ → Poly a b
  | 0 => H 0
  | m+1 => H (m+1) + v * convolution H m

lemma peel_coeff (R : GridPoly a b) (p q : Grid a b) (m n : ℕ) :
    (peel^[m] R p q).coeff (n+1) = (R p q).coeff (n+1+m) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',peel,coeff_add,coeff_C,if_neg (by omega),add_zero,
      coeff_divX,ih,show n+1+1+m=n+1+(m+1) by omega]

lemma peel_value (H : ℕ → Poly a b)
    (hH : ∀ m p q, (R p q).coeff m = atPair p q (H m))
    (p q : Grid a b) (m : ℕ) :
    (peel^[m] R p q).coeff 0 = atPair p q (convolution H m) := by
  induction m with
  | zero => exact hH _ _ _
  | succ m ih =>
    rw [Function.iterate_succ_apply',peel,coeff_add,coeff_C_zero,coeff_divX,peel_coeff,
      show 0+1+m=m+1 by omega,hH,ih,convolution,map_add]
    simp [atPair,v]

theorem extract (H : ℕ → Poly a b)
    (hH : ∀ m p q, (R p q).coeff m = atPair p q (H m)) (h : rational G R D = 0)
    (m : ℕ) : M G (convolution H m * D) = 0 := by
  have h0 : rational G (peel^[m] R) D = 0 := by
    induction m with
    | zero => exact h
    | succ m ih => rw [Function.iterate_succ_apply'];exact peel_zero ih
  rw [M,fold_apply,← init_zero h0]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  rw [peel_value H hH]
  simp [atPair];ring

def adjust (H C : ℕ → Poly a b) : ℕ → Poly a b
  | 0 => H 0 + C 0
  | m+1 => H (m+1) + C (m+1) + v * C m

lemma conv_adjust (H C : ℕ → Poly a b) (m : ℕ) :
    convolution (adjust H C) m = convolution H m + C m := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [convolution,adjust,ih,convolution,mul_add]
    rw [show ∀ x y z w : Poly a b, x+y+z+(w+z) = x+w+y from fun x y z w => by
      rw [show x+y+z+(w+z) = x+w+y+(z+z) by ring,CharTwo.add_self_eq_zero,add_zero]]

theorem extract_adjust (H C : ℕ → Poly a b)
    (hH : ∀ m p q, (R p q).coeff m = atPair p q (H m))
    (hC : ∀ m, C m ∈ span a b (fun _ _ s t => s < a ∧ t < b))
    (hD : D ∈ span a b (fun _ _ s t => s ≤ a ∧ t ≤ b))
    (h : rational G R D = 0) (m : ℕ) :
    M G (convolution (adjust H C) m * D) = 0 := by
  rw [conv_adjust,add_mul,map_add,extract H hH h,zero_add]
  exact free_target G (span_mul (hC m) hD (by intros;omega))
end
end Harborth.OddGrid.Slot.Lim
end

/-! ### LiftGoal -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

def topA (u : SpecVec a b l m) : Poly a b :=
  ∑ i, u i • mono i.1.val i.2.1.val (S a i.2.2.val) (Tm a b i.2.2.val)
def topB (u : SpecVec a b l m) : Poly a b :=
  ∑ i, u i • mono i.1.val i.2.1.val (Tm b a i.2.2.val) (S b i.2.2.val)

def inside (a b : ℕ) : Pred := fun _ _ s t => s<a ∧ t<b

def BuildA (G : B1 a b 1) := ∀ j, 1 ≤ j → j ≤ a →
  ∀ u ∈ limA G j, ∃ T : Tail a b, Nonempty (PosA G j T) ∧
    xi * T.e j + topA u ∈ span a b (inside a b)

def BuildB (G : B1 a b 1) := ∀ j, 1 ≤ j → j ≤ b →
  ∀ u ∈ limB G j, ∃ T : Tail a b, Nonempty (PosB G j T) ∧
    eta * T.e j + topB u ∈ span a b (inside a b)

def DivideA (a b : ℕ) := ∀ j, 1 ≤ j → j ≤ a →
  ∀ D ∈ span a b (fun x y s t => y+j<b ∧ t=b ∧
    ((s<a ∧ x+j≤a) ∨ (s=a ∧ x≤a))), diagA D →
    ∃ U ∈ span a b (fun x y s t => y+j<b ∧ t=b ∧ s<a ∧ x+j<a), D = xi * U

def DivideB (a b : ℕ) := ∀ j, 1 ≤ j → j ≤ b →
  ∀ D ∈ span a b (fun x y s t => x+j<a ∧ s=a ∧
    ((t<b ∧ y+j≤b) ∨ (t=b ∧ y≤b))), diagB D →
    ∃ U ∈ span a b (fun x y s t => x+j<a ∧ s=a ∧ t<b ∧ y+j<b), D = eta * U
end
end Harborth.OddGrid.Slot.Lim
end

/-! ### LiftEdge -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

open Polynomial

lemma convolution_sum (H : ℕ → Poly a b) (n : ℕ) :
    convolution H n = ∑ i ∈ Finset.range (n+1), v^i * H (n-i) := by
  induction n with
  | zero => simp [convolution]
  | succ n ih =>
    rw [sum_range_succ',convolution,ih,mul_sum]
    simp only [pow_zero,one_mul,Nat.sub_zero,Nat.succ_sub_succ_eq_sub,pow_succ',mul_assoc]
    rw [add_comm]

lemma edge_calc (P : Polynomial (K a b)) (u z : K a b) (k n : ℕ) (hk : k ≤ a+b) :
    (∑ i ∈ Finset.range (n+1),
      (C (u^i * ((P.coeff (n-i)) * z * u ^ S a k)) * X ^ (i+Tm a b k) : Polynomial (K a b)).coeff b) =
    (C (z * u ^ k) * P * X ^ (k-a)).coeff n := by
  rw [coeff_mul_X_pow',coeff_C_mul]
  simp only [coeff_C_mul_X_pow]
  by_cases h : k-a ≤ n
  · rw [if_pos h,sum_eq_single_of_mem (k-a) (mem_range.mpr (by omega))]
    · rw [if_pos (by unfold Tm;omega)]
      have e := pow_add u (k-a) (S a k)
      rw [show k-a+S a k = k by unfold S;omega] at e
      rw [e];ring
    intro i _ hi
    rw [if_neg (by unfold Tm;omega)]
  rw [if_neg h]
  apply sum_eq_zero; intro i hi
  simp only [mem_range] at hi
  rw [if_neg (by unfold Tm;omega)]

def H_A (P : Coeff a b l m) (n : ℕ) := topA (a:=a) (b:=b) (l:=l) (m:=m) (fun i => (P i).coeff n)
def edgeA (p : O a) (q : O b) : Poly a b →ₐ[K a b] Polynomial (K a b) :=
  MvPolynomial.aeval ![C (x p), C (y q), C (x p), X]

lemma edgeA_mono (p : O a) (q : O b) (e g h d : ℕ) :
    edgeA p q (mono e g h d) = C (x p ^ e * y q ^ g * x p ^ h) * X ^ d := by
  simp [edgeA,mono]
lemma edgeA_v (p : O a) (q : O b) : edgeA p q v = C (x p) * X := by simp [edgeA,v]
lemma edgeA_xi (p : O a) (q : O b) : edgeA p q xi = 0 := by simp [edgeA,xi,CharTwo.add_self_eq_zero]

def lastA (P : Coeff a b l m) (p : O a) (q : O b) :=
  ∑ i, C (x p ^ i.1.val * y q ^ i.2.1.val * x p ^ i.2.2.val) * P i * X ^ (i.2.2.val-a)

lemma lastA_eq (P : Coeff a b l m) (p : O a) (q : O b) (n : ℕ) :
    (edgeA p q (convolution (H_A P) n)).coeff b = (lastA P p q).coeff n := by
  rw [convolution_sum,lastA]
  simp only [map_sum,map_mul (edgeA p q),map_pow (edgeA p q),H_A,topA,map_smul,edgeA_mono,edgeA_v,
    mul_sum,finsetSum_coeff]
  rw [sum_comm]
  apply sum_congr rfl;intro i _
  rw [← edge_calc (P i) (x p) (x p ^ i.1.val * y q ^ i.2.1.val) i.2.2.val n (by omega)]
  apply sum_congr rfl; intro r _
  simp only [Algebra.smul_def,algebraMap_eq,map_mul,map_pow,pow_add,mul_pow]
  congr 1
  ring
theorem vanA {z : T a b → Ext a b} {f : Vect a b l m}
    (hf : f ∈ ker (evalA z l m).mulVecLin) (p : O a) (q : O b) :
    value z f p q (.inl p) = 0 := by
  let U := (evalA z l m).mulVecLin f
  have hU : U = 0 := hf
  have e : value z f p q (.inl p) =
      ∑ r : Fin m, emb a b (y q) ^ r.val * U (p,r) := by
    simp only [U,mulVecLin_apply,mulVec,dotProduct,evalA,of_apply,
      mul_sum,ite_mul,mul_ite,zero_mul,mul_zero]
    rw [sum_comm]
    unfold value
    apply sum_congr rfl
    intro i _
    rw [sum_ite_eq' _ i.2.1]
    simp only [mem_univ,if_true]
    ring
  simp [e,hU]

lemma lastA_zero {P : Coeff a b l m} {f : Vect a b l m}
    (hf : f ∈ ker (evalA labA l m).mulVecLin) (hn : Normalized a f P)
    (p : O a) (q : O b) (n : ℕ) :
    (edgeA p q (convolution (H_A P) n)).coeff b = 0 := by
  have z : lastA P p q = 0 := by
    apply inc_inj
    rw [map_zero,← vanA hf p q,lastA,value,map_sum]
    apply sum_congr rfl;intro i _
    simp only [map_mul,map_pow,inc_emb,hn i,labA,Sum.elim_inl,mul_pow,tau,eps]
    have e := pow_add (inc (X : Polynomial (K a b))) (S a i.2.2.val) (i.2.2.val-a)
    rw [show S a i.2.2.val+(i.2.2.val-a)=i.2.2.val by unfold S;omega] at e
    rw [e];ring
  rw [lastA_eq,z,coeff_zero]
end
end Harborth.OddGrid.Slot.Lim
end

/-! ### LiftEdgeB -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

open Polynomial
lemma edge_calcB (P : Polynomial (K a b)) (u z : K a b) (k n : ℕ) (hk : k ≤ a+b) :
    (∑ i ∈ Finset.range (n+1),
      (C (u^i * ((P.coeff (n-i)) * z * u ^ S b k)) * X ^ (i+Tm b a k) : Polynomial (K a b)).coeff a) =
    (C (z * u ^ k) * P * X ^ (k-b)).coeff n := by
  rw [coeff_mul_X_pow',coeff_C_mul]
  simp only [coeff_C_mul_X_pow]
  by_cases h : k-b ≤ n
  · rw [if_pos h,sum_eq_single_of_mem (k-b) (mem_range.mpr (by omega))]
    · rw [if_pos (by unfold Tm;omega)]
      have e := pow_add u (k-b) (S b k)
      rw [show k-b+S b k = k by unfold S;omega] at e
      rw [e];ring
    intro i _ hi
    rw [if_neg (by unfold Tm;omega)]
  rw [if_neg h]
  apply sum_eq_zero; intro i hi
  simp only [mem_range] at hi
  rw [if_neg (by unfold Tm;omega)]

def H_B (P : Coeff a b l m) (n : ℕ) := topB (a:=a) (b:=b) (l:=l) (m:=m) (fun i => (P i).coeff n)
def edgeB (p : O a) (q : O b) : Poly a b →ₐ[K a b] Polynomial (K a b) :=
  MvPolynomial.aeval ![C (x p), C (y q), X, C (y q)]

lemma edgeB_mono (p : O a) (q : O b) (e g h d : ℕ) :
    edgeB p q (mono e g h d) = C (x p ^ e * y q ^ g * y q ^ d) * X ^ h := by
  simp [edgeB,mono];ring
lemma edgeB_v (p : O a) (q : O b) : edgeB p q v = C (y q) * X := by simp [edgeB,v]
lemma edgeB_eta (p : O a) (q : O b) : edgeB p q eta = 0 := by simp [edgeB,eta,CharTwo.add_self_eq_zero]

def lastB (P : Coeff a b l m) (p : O a) (q : O b) :=
  ∑ i, C (x p ^ i.1.val * y q ^ i.2.1.val * y q ^ i.2.2.val) * P i * X ^ (i.2.2.val-b)

lemma lastB_eq (P : Coeff a b l m) (p : O a) (q : O b) (n : ℕ) :
    (edgeB p q (convolution (H_B P) n)).coeff a = (lastB P p q).coeff n := by
  rw [convolution_sum,lastB]
  simp only [map_sum,map_mul (edgeB p q),map_pow (edgeB p q),H_B,topB,map_smul,edgeB_mono,edgeB_v,
    mul_sum,finsetSum_coeff]
  rw [sum_comm]
  apply sum_congr rfl;intro i _
  rw [← edge_calcB (P i) (y q) (x p ^ i.1.val * y q ^ i.2.1.val) i.2.2.val n (by omega)]
  apply sum_congr rfl; intro r _
  simp only [Algebra.smul_def,algebraMap_eq,map_mul,map_pow,pow_add,mul_pow]
  congr 1
  ring
lemma lastB_zero {P : Coeff a b l m} {f : Vect a b l m}
    (hf : f ∈ ker (evalB labB l m).mulVecLin) (hn : Normalized b f P)
    (p : O a) (q : O b) (n : ℕ) :
    (edgeB p q (convolution (H_B P) n)).coeff a = 0 := by
  have z : lastB P p q = 0 := by
    apply inc_inj
    rw [map_zero,← vanB hf p q,lastB,value,map_sum]
    apply sum_congr rfl;intro i _
    simp only [map_mul,map_pow,inc_emb,hn i,labB,Sum.elim_inr,mul_pow,tau,eps]
    have e := pow_add (inc (X : Polynomial (K a b))) (S b i.2.2.val) (i.2.2.val-b)
    rw [show S b i.2.2.val+(i.2.2.val-b)=i.2.2.val by unfold S;omega] at e
    rw [e];ring
  rw [lastB_eq,z,coeff_zero]
end
end Harborth.OddGrid.Slot.Lim
end

/-! ### LiftInterp -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

open Polynomial

lemma span_split {P Q : Pred} {D : Poly a b}
    (h : D ∈ span a b (fun x y s t => P x y s t ∨ Q x y s t)) :
    ∃ A ∈ span a b P, ∃ B ∈ span a b Q, D = A+B := by
  have r : span a b (fun x y s t => P x y s t ∨ Q x y s t) ≤ span a b P ⊔ span a b Q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,s,t,h|h,rfl⟩
    · exact Submodule.mem_sup_left (mono_mem h)
    exact Submodule.mem_sup_right (mono_mem h)
  obtain ⟨A,ha,B,hb,he⟩ := Submodule.mem_sup.mp (r h)
  exact ⟨A,ha,B,hb,he.symm⟩

lemma vals {Z : Type} [Field Z] {u : O a → Z} (hu : Function.Injective u) (g : O a → Z) :
    ∃ c : O a → Z, ∀ p, g p = ∑ i, c i * u p ^ i.val := by
  let D : Matrix (O a) (O a) Z := Matrix.of fun p i => u p ^ i.val
  have inj : Function.Injective Dᵀ.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hu
    intro i
    simp_rw [mul_comm (f _)]
    exact congrFun hf i
  have full : LinearMap.range D.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change D.rank = _
    rw [← rank_transpose,Matrix.rank,finrank_range_of_inj inj]
  obtain ⟨c,hc⟩ := LinearMap.range_eq_top.mp full g
  refine ⟨c,fun p => ?_⟩
  rw [← hc]
  simp only [D,mulVecLin_apply,mulVec,dotProduct,of_apply]
  exact sum_congr rfl fun i _ => mul_comm (u p ^ i.val) (c i)

lemma eval_edgeA (D : Poly a b) (p : O a) (q t : O b) :
    atPair (p,q) (p,t) D = (edgeA p q D).eval (y t) := by
  have he : (Polynomial.aeval (y (a:=a) t)).comp (edgeA p q) =
      MvPolynomial.aeval ![x p,y q,x p,y t] := by
    ext i;fin_cases i <;> simp [edgeA]
  have eq := DFunLike.congr_fun he D
  simpa only [atPair,AlgHom.toLinearMap_apply,AlgHom.comp_apply,Polynomial.coe_aeval_eq_eval] using eq.symm

lemma lowA {D : Poly a b} (h : D ∈ span a b (fun _ _ _ t => t<b)) (p : O a) (q : O b) :
    (edgeA p q D).coeff b = 0 := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,g,h,d,hd,rfl⟩ := h
    rw [edgeA_mono,coeff_C_mul_X_pow,if_neg (by omega)]
  | zero => simp
  | add _ _ _ _ i k => rw [map_add,coeff_add,i,k,add_zero]
  | smul r _ _ i => rw [map_smul,coeff_smul,i,smul_zero]

lemma pureA {D : Poly a b} (h : D ∈ span a b (fun _ _ _ t => t=b)) (p : O a) (q : O b) :
    edgeA p q D = C ((edgeA p q D).coeff b) * X ^ b := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,g,h,d,rfl,rfl⟩ := h
    rw [edgeA_mono,coeff_C_mul_X_pow,if_pos rfl]
  | zero => simp
  | add _ _ _ _ i k => rw [map_add,coeff_add,map_add,add_mul,← i,← k]
  | smul r _ _ i =>
    rw [map_smul,coeff_smul,smul_eq_mul,map_mul,mul_assoc,← i,Algebra.smul_def,algebraMap_eq]

lemma interpA (ha : 2 ≤ a) {D : Poly a b}
    (h : D ∈ span a b (fun _ y _ t => y+j < b ∧ t<b)) :
    ∃ R ∈ span a b (fun x y s t => x≤a+1 ∧ y+j < b ∧ s<a ∧ t<b),
      ∀ p q, edgeA p q D = edgeA p q R := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,g,h,d,⟨hg,hd⟩,rfl⟩ := h
    obtain ⟨c,hc⟩ := vals (xin (a:=a) (h:=b)) (fun p => x p ^ e * x p ^ h)
    refine ⟨∑ i, c i • mono (min i.val (a+1)) g (i.val-(a+1)) d, ?_, ?_⟩
    · apply Submodule.sum_mem;intro i _
      exact Submodule.smul_mem _ _ (mono_mem (by have h : i.val < 2*a+1 := i.isLt;omega))
    intro p q
    rw [edgeA_mono,show x p^e * y q^g * x p^h = (x p^e * x p^h) * y q^g by ring,hc p]
    simp only [sum_mul,map_sum,map_smul,edgeA_mono]
    apply sum_congr rfl;intro i _
    simp only [Algebra.smul_def,algebraMap_eq,map_mul,map_pow]
    have ep := pow_add (C (x (h:=b) p)) (min i.val (a+1)) (i.val-(a+1))
    rw [show min i.val (a+1) + (i.val-(a+1)) = i.val by omega] at ep
    rw [ep];ring
  | zero => exact ⟨0,Submodule.zero_mem _,fun _ _ => rfl⟩
  | add _ _ _ _ i k =>
    obtain ⟨A,hA,a⟩ := i
    obtain ⟨B,hB,b⟩ := k
    exact ⟨_,Submodule.add_mem _ hA hB,fun p q => by rw [map_add,map_add,a,b]⟩
  | smul r _ _ i =>
    obtain ⟨A,hA,a⟩ := i
    exact ⟨_,Submodule.smul_mem _ r hA,fun p q => by rw [map_smul,map_smul,a]⟩

lemma eval_edgeB (D : Poly a b) (p t : O a) (q : O b) :
    atPair (p,q) (t,q) D = (edgeB p q D).eval (x t) := by
  have he : (Polynomial.aeval (x (h:=b) t)).comp (edgeB p q) =
      MvPolynomial.aeval ![x p,y q,x t,y q] := by
    ext i;fin_cases i <;> simp [edgeB]
  have eq := DFunLike.congr_fun he D
  simpa only [atPair,AlgHom.toLinearMap_apply,AlgHom.comp_apply,Polynomial.coe_aeval_eq_eval] using eq.symm

lemma lowB {D : Poly a b} (h : D ∈ span a b (fun _ _ s _ => s<a)) (p : O a) (q : O b) :
    (edgeB p q D).coeff a = 0 := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,g,h,d,hd,rfl⟩ := h
    rw [edgeB_mono,coeff_C_mul_X_pow,if_neg (by omega)]
  | zero => simp
  | add _ _ _ _ i k => rw [map_add,coeff_add,i,k,add_zero]
  | smul r _ _ i => rw [map_smul,coeff_smul,i,smul_zero]

lemma pureB {D : Poly a b} (h : D ∈ span a b (fun _ _ s _ => s=a)) (p : O a) (q : O b) :
    edgeB p q D = C ((edgeB p q D).coeff a) * X ^ a := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,g,h,d,rfl,rfl⟩ := h
    rw [edgeB_mono,coeff_C_mul_X_pow,if_pos rfl]
  | zero => simp
  | add _ _ _ _ i k => rw [map_add,coeff_add,map_add,add_mul,← i,← k]
  | smul r _ _ i =>
    rw [map_smul,coeff_smul,smul_eq_mul,map_mul,mul_assoc,← i,Algebra.smul_def,algebraMap_eq]

lemma interpB (hb : 2 ≤ b) {D : Poly a b}
    (h : D ∈ span a b (fun x _ s _ => x+j < a ∧ s<a)) :
    ∃ R ∈ span a b (fun x y s t => y≤b+1 ∧ x+j < a ∧ t<b ∧ s<a),
      ∀ p q, edgeB p q D = edgeB p q R := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,g,h,d,⟨hg,hd⟩,rfl⟩ := h
    obtain ⟨c,hc⟩ := vals (yin (a:=a) (h:=b)) (fun q => y q ^ g * y q ^ d)
    refine ⟨∑ i, c i • mono e (min i.val (b+1)) h (i.val-(b+1)), ?_, ?_⟩
    · apply Submodule.sum_mem;intro i _
      exact Submodule.smul_mem _ _ (mono_mem (by have h : i.val < 2*b+1 := i.isLt;omega))
    intro p q
    rw [edgeB_mono,show x p^e * y q^g * y q^d = (y q^g * y q^d) * x p^e by ring,hc q]
    simp only [sum_mul,map_sum,map_smul,edgeB_mono]
    apply sum_congr rfl;intro i _
    simp only [Algebra.smul_def,algebraMap_eq,map_mul,map_pow]
    have ep := pow_add (C (y (a:=a) q)) (min i.val (b+1)) (i.val-(b+1))
    rw [show min i.val (b+1) + (i.val-(b+1)) = i.val by omega] at ep
    rw [ep];ring
  | zero => exact ⟨0,Submodule.zero_mem _,fun _ _ => rfl⟩
  | add _ _ _ _ i k =>
    obtain ⟨A,hA,a⟩ := i
    obtain ⟨B,hB,b⟩ := k
    exact ⟨_,Submodule.add_mem _ hA hB,fun p q => by rw [map_add,map_add,a,b]⟩
  | smul r _ _ i =>
    obtain ⟨A,hA,a⟩ := i
    exact ⟨_,Submodule.smul_mem _ r hA,fun p q => by rw [map_smul,map_smul,a]⟩
end
end Harborth.OddGrid.Slot.Lim
end

/-! ### LiftStep -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

open Polynomial
variable {n : ℕ}
def RimA (a b j n : ℕ) : Pred := fun x y s t =>
  x ≤ a+1 ∧ y+j<b ∧ s<a ∧ t<b ∧ (n ≤ j → s+1=a ∧ x+j ≤ a+1+n)

def InputA (a b j n : ℕ) : Pred := fun x y s t =>
  x ≤ a+1 ∧ y+j<b ∧ s≤a ∧ t≤b ∧ (n ≤ j → ((t=b ∧ s<a ∧ x+j≤a) ∨ (s=a ∧ x+j≤a+n)))

def NextA (a b j n : ℕ) : Pred := fun x y s t =>
  x ≤ a+1 ∧ x+j ≤ a+1+n ∧ y+j < b ∧ s ≤ a ∧ t ≤ b

def RimB (a b j n : ℕ) : Pred := fun x y s t =>
  y ≤ b+1 ∧ x+j<a ∧ t<b ∧ s<a ∧ (n ≤ j → t+1=b ∧ y+j ≤ b+1+n)

def InputB (a b j n : ℕ) : Pred := fun x y s t =>
  y ≤ b+1 ∧ x+j<a ∧ t≤b ∧ s≤a ∧ (n ≤ j → ((s=a ∧ t<b ∧ y+j≤b) ∨ (t=b ∧ y+j≤b+n)))

def NextB (a b j n : ℕ) : Pred := fun x y s t =>
  y ≤ b+1 ∧ y+j ≤ b+1+n ∧ x+j < a ∧ t ≤ b ∧ s ≤ a
end
end Harborth.OddGrid.Slot.Lim
end

/-! ### LiftPath -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

variable {n : ℕ}

theorem path {Z : Type} (I : ℕ → Z → Prop) (P : ℕ → Z → Z → Prop)
    (z : Z) (base : ∃ c, I 0 c ∧ P 0 z c)
    (step : ∀ n c, I n c → ∃ d, I (n+1) d ∧ P (n+1) c d) :
    ∃ C : ℕ → Z, (∀ n, I n (C n)) ∧ P 0 z (C 0) ∧ ∀ n, P (n+1) (C n) (C (n+1)) := by
  obtain ⟨c,hc,pc⟩ := base
  choose d hd pd using step
  let C : ∀ n, {x // I n x} := Nat.rec (motive:=fun n => {x // I n x})
    ⟨c,hc⟩ (fun n x => ⟨d n x.val x.property,hd n _ _⟩)
  exact ⟨fun n => (C n).val, fun n => (C n).property, pc, fun n => pd n _ (C n).property⟩

def before (H : ℕ → Poly a b) (n : ℕ) (c : Poly a b) := H n + v*c

lemma ad_before (H C : ℕ → Poly a b) (n : ℕ) (c : Poly a b)
    (e : c = if n = 0 then 0 else C (n-1)) :
    adjust H C n = before H n c + C n := by
  subst c
  cases n with
  | zero => simp [adjust,before]
  | succ n => simp [adjust,before];ring
end
end Harborth.OddGrid.Slot.Lim
end

/-! ### LiftBuild -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

def makeTail (E : ℕ → Poly a b) (j : ℕ) : Tail a b where
  e i := if i ≤ j then E (j-i) else 0
  r i := if i ≤ j then convolution E (j-i) else 0
  recurs i := by
    by_cases h : i<j
    · rw [if_pos (by omega),if_pos (by omega),if_pos (by omega),
        show j-i = (j-(i+1))+1 by omega,convolution]
    by_cases h' : i=j
    · subst i;simp [convolution]
    simp [show ¬ i ≤ j by omega,show ¬ i+1 ≤ j by omega]
  finite := ⟨j+1,fun i hi => if_neg (by omega)⟩

lemma getTail (N : ℕ → Poly a b) (L : Poly a b) (kind : ℕ → Pred)
    (h : ∀ n, n ≤ j → ∃ E ∈ span a b (kind (j-n)), N n = L*E) :
    ∃ T : Tail a b, (∀ i, j < i → T.r i = 0) ∧
      (∀ i, T.e i ∈ span a b (kind i)) ∧ (∀ i, i ≤ j → convolution N (j-i) = L*T.r i) ∧
      N 0 = L*T.e j := by
  choose! E he hz using h
  have e (n) (hn : n ≤ j) : convolution N n = L * convolution E n := by
    induction n with
    | zero => exact hz 0 hn
    | succ n ih =>
      rw [convolution,convolution,ih (by omega),hz _ hn]
      ring
  refine ⟨makeTail E j,fun i hi => if_neg (by omega),?_,?_,?_⟩
  · intro i
    by_cases hi : i ≤ j
    · simpa [makeTail,hi,Nat.sub_sub_self hi] using he (j-i) (by omega)
    simp [makeTail,hi]
  · intro i hi
    simpa [makeTail,hi] using e (j-i) (by omega)
  simpa [makeTail] using hz 0 (by omega)

lemma repr_lim {S0 : Submodule (Ext a b) (Vect a b l m)} {n : ℕ}
    {u : SpecVec a b l m} (h : u ∈ reduced n (fun i => i.2.2.val) S0) :
    ∃ f ∈ S0, ∃ P, Normalized n f P ∧ (∀ i, (P i).coeff 0 = u i) := by
  obtain ⟨g,⟨f,hf,eq⟩,c⟩ := h
  exact ⟨f,hf,g,fun i => (congrFun eq i).symm,c⟩
lemma coeffA (P : Coeff a b l m) (n : ℕ) (p q : Grid a b) :
    (gridA P p q).coeff n = atPair p q (H_A P n) := by
  simp only [gridA,H_A,topA,map_sum,map_smul,smul_eq_mul,Polynomial.finsetSum_coeff,
    Polynomial.coeff_mul_C]

lemma coeffB (P : Coeff a b l m) (n : ℕ) (p q : Grid a b) :
    (gridB P p q).coeff n = atPair p q (H_B P n) := by
  simp only [gridB,H_B,topB,map_sum,map_smul,smul_eq_mul,Polynomial.finsetSum_coeff,
    Polynomial.coeff_mul_C]
end
end Harborth.OddGrid.Slot.Lim
end
