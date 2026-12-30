import Harborth.EvenGrid.Dual
import Harborth.EvenGrid.Inject
import Harborth.EvenGrid.Division
import Harborth.OneGrid.EvenSpace.Api
import Harborth.OneGrid.EvenLifts.ProductTests

/-!
# Injectivity for an even grid: Exchange
Paper: Section `sec:even`, Proposition `prop:inj`.
Parts: BridgeLift, BridgeRow, ExchangeSlot, ExchangeReady, ExchangeField, ExchangeMatrix,
ExchangeLimit, Exchange, DualBase, DualTail, DualReady, DualMiddle, .... Last result: `build_both`.
-/

/-! ### BridgeLift -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common Finset
noncomputable section
variable {a b j i : ℕ} {G : B1 a b} {T U V : Tail a b} {D : Poly a b}
set_option maxHeartbeats 1000000

theorem from_table {P : Path.Powers → Prop} {L : Ordered.Slot a b}
    (h : L ∈ Ordered.spanOf P) :
    ∃ f : Poly a b, f ∈ span a b (fun x y s t => P ⟨y,x,t,s⟩) ∧ tab f = L := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨e,he,rfl⟩ := hf
    exact ⟨mono e.s e.u e.y e.v,mono_mem he,tab_mono ..⟩
  | zero => exact ⟨0,Submodule.zero_mem _,map_zero _⟩
  | add _ _ _ _ p q =>
    obtain ⟨f,hf,rfl⟩ := p
    obtain ⟨g,hg,rfl⟩ := q
    exact ⟨_,Submodule.add_mem _ hf hg,map_add _ _ _⟩
  | smul c _ _ p =>
    obtain ⟨f,hf,rfl⟩ := p
    exact ⟨_,Submodule.smul_mem _ c hf,map_smul _ _ _⟩

def finiteTail (j : ℕ) (f : ℕ → Poly a b) : Tail a b where
  e i := if i ≤ j then f i else 0
  r i := ∑ h ∈ range (j+1-i), v ^ h * f (i+h)
  recurs i := by
    split
    · rw [show j+1-i = (j+1-(i+1))+1 by omega,sum_range_succ']
      simp only [pow_zero,one_mul,add_zero,mul_sum,pow_succ',mul_assoc]
      rw [add_comm]
      congr 1
      apply sum_congr rfl; intro h _
      rw [show i+(h+1)=i+1+h by omega]
    · simp [show j+1-i = 0 by omega,show j+1-(i+1)=0 by omega]
  finite := ⟨j+1, fun i hi => by simp [Nat.sub_eq_zero_of_le hi]⟩

theorem tab_finite {f : ℕ → Poly a b} {z : ℕ → Ordered.Slot a b}
    (h : ∀ i, i ≤ j → tab (f i) = z i) (i : ℕ) :
    tab ((finiteTail j f).r i) = Positive.tail j i z := by
  have hv : tab (v : Poly a b) = Positive.V a b := by
    funext q p t r; simp [tab_apply,v,Positive.V]
  simp only [finiteTail,Positive.tail,map_sum,map_mul,map_pow,hv]
  apply sum_congr rfl; intro n hn
  rw [h _ (by have := mem_range.mp hn; omega)]

end
end Harborth.EvenGrid.Inject
end

/-! ### BridgeRow -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common Finset
noncomputable section
variable {a b j i : ℕ} {G : B1 a b} {T U V : Tail a b} {D : Poly a b}
set_option maxHeartbeats 1000000

def capA (a b : ℕ) : Pred := fun x y s t =>
  x+s+2 ≤ 2*a ∧ y+t+2 ≤ 2*b ∧ x+t+3 ≤ a+b ∧ y+s+2 ≤ a+b
def capB (a b : ℕ) : Pred := fun x y s t =>
  x+s+2 ≤ 2*a ∧ y+t+2 ≤ 2*b ∧ x+t+2 ≤ a+b ∧ y+s+3 ≤ a+b

def rim (a b : ℕ) : Pred := fun _ _ s t => s+1=a ∨ t+1=b
def gapA (a b : ℕ) : Pred := fun x y s t => x+1=a ∧ s+1=a ∧ y+1<b ∧ t+1<b
def gapB (a b : ℕ) : Pred := fun x y s t => y+1=b ∧ t+1=b ∧ x+1<a ∧ s+1<a

structure Row (G : B1 a b) (R C : Pred) (T : Tail a b) (Z : Poly a b) : Prop where
  reg : Regular G T
  edge : ∀ i, 0 < i → T.e i ∈ span a b (rim a b)
  diff : T.r 0 + Z ∈ span a b R
  caps : Z ∈ span a b C
  bound : T.r 0 ∈ span a b C
  source : Z ∈ span a b (fun x y _ _ => x+1<a ∧ y+1<b)

theorem finite_regular {f : ℕ → Poly a b} {z : ℕ → Ordered.Slot a b}
    (eq : ∀ i, i ≤ j → tab (f i) = z i)
    (size : ∀ i, i ≤ j → f i ∈ span a b (dim a b i))
    (ok : ∀ i, i ≤ j → ∀ x y s t, tbox a b i x y s t →
      Positive.M G (Ordered.wz a b * Positive.tail j i z * Ordered.mono ⟨y,x,t,s⟩) = 0) :
    Regular G (finiteTail j f) := by
  constructor
  · intro i; simp only [finiteTail]; split
    · exact size i ‹_›
    · exact Submodule.zero_mem _
  · intro i E he
    by_cases hi : i ≤ j
    · apply span_test he
      intro x y s t ht
      change Positive.M G (tab _) = 0
      rw [map_mul tab,map_mul tab,tab_wz,tab_finite eq,tab_mono]
      exact ok i hi _ _ _ _ ht
    · simp [finiteTail,show j+1-i = 0 by omega]

end
end Harborth.EvenGrid.Inject
end

/-! ### ExchangeSlot -/
section
namespace Harborth.EvenGrid.Exchange
open Common Common.Ordered Common.Path Finset Positive Special
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 1200000

def turn (e : Powers) : Powers := ⟨e.s,e.u,e.y,e.v⟩

def act : Slot a d ≃+* Slot d a where
  toFun L p q r t := scalar (L q p t r)
  invFun L q p t r := scalar.symm (L p q r t)
  left_inv L := by funext q p t r; exact scalar.symm_apply_apply _
  right_inv L := by funext p q r t; exact scalar.apply_symm_apply _
  map_mul' L R := by funext p q r t; exact map_mul scalar _ _
  map_add' L R := by funext p q r t; exact map_add scalar _ _

theorem act_smul (c : K a d) (L : Slot a d) : act (c • L) = scalar c • act L := by
  funext p q r t
  exact map_mul scalar c _

theorem act_mono (e : Powers) : act (mono (a:=a) (d:=d) e) = mono (turn e) := by
  funext p q r t
  simp only [act,RingEquiv.coe_mk,Equiv.coe_fn_mk,mono,turn,map_mul,map_pow,uy,sx]
  ring

theorem act_span {P Q : Powers → Prop} (h : ∀ e, P e → Q (turn e))
    {L : Slot a d} (hl : L ∈ spanOf P) : act L ∈ spanOf Q := by
  induction hl using Submodule.span_induction with
  | mem v hv => obtain ⟨e,he,rfl⟩ := hv; rw [act_mono]; exact mon_mem _ (h _ he)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ ih ik => rw [map_add]; exact add_mem ih ik
  | smul c _ _ ih => rw [act_smul]; exact Submodule.smul_mem _ _ ih

theorem back_span {P Q : Powers → Prop} (h : ∀ e, P e → Q (turn e))
    {L : Slot d a} (hl : L ∈ spanOf P) : act.symm L ∈ spanOf Q := by
  induction hl using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨e,he,rfl⟩ := hv
    rw [show act.symm (mono (a:=d) (d:=a) e) = mono (turn e) from
      act.injective (by rw [RingEquiv.apply_symm_apply,act_mono]; rfl)]
    exact mon_mem _ (h _ he)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ ih ik => rw [map_add]; exact add_mem ih ik
  | smul c v _ ih =>
    rw [show act.symm (c • v) = scalar.symm c • act.symm v from
      act.injective (by rw [act_smul,RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply,
        RingEquiv.apply_symm_apply])]
    exact Submodule.smul_mem _ _ ih

theorem sf (x : F) : scalar (algebraMap F (K a d) x) = algebraMap F (K d a) x := by
  rcases (show ∀ r : F, r = 0 ∨ r = 1 by decide) x with rfl|rfl <;> simp

end
end Harborth.EvenGrid.Exchange
end

/-! ### ExchangeReady -/
section
namespace Harborth.EvenGrid.Exchange
open Common Common.Ordered Common.Path Finset Harborth.EvenGrid.Positive Special
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 1200000

theorem weight_w (D : B1 a d) (p : A a) (q : A d) (r : A a) (t : A d) :
    scalar (w D p q r t) = w (graph D) q p t r := by
  simp only [w,weight,bit,graph,map_mul,map_add,map_prod,map_inv₀,sx,uy,sf]
  simp [edge,side]
  ring

theorem mapped (D : B1 a d) (L : Slot a d) : scalar (M D L) = M (graph D) (act L) := by
  simp only [M,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_mul,weight_w]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  rfl

theorem wz_act : act (wz a d) = wz d a := by
  funext p q r t
  change scalar ((s p + s r)*(u q + u t)) = _
  rw [map_mul,map_add,map_add,sx,sx,uy,uy,mul_comm]
  rfl

theorem eta_act : act (eta a d) = Special.xi d a := by
  funext p q r t
  change scalar (u q + u t) = _
  rw [map_add,uy,uy]
  rfl

theorem V_act : act (Positive.V a d) = Positive.V d a := by
  funext p q r t
  change scalar (s r * u t) = _
  rw [map_mul,sx,uy,mul_comm]
  rfl

theorem tail_act (i j : ℕ) (e : ℕ → Slot d a) :
    act (Positive.tail j i (fun k => act.symm (e k))) = Positive.tail j i e := by
  simp only [Positive.tail,map_sum,map_mul,map_pow,V_act,RingEquiv.apply_symm_apply]

def ready {D : B1 a d} {z : ℕ → Slot d a} (h : ReadyA (graph D) j z) :
    ReadyB D j (fun k => act.symm (z k)) where
  e k := act.symm (h.e k)
  same i hi := congrArg act.symm (h.same i hi)
  correction := by
    rw [← map_add]
    exact back_span (fun _ he => he) h.correction
  tests i hi f hf := by
    apply scalar.injective
    rw [mapped,map_zero,map_mul act,map_mul act,wz_act,tail_act,act_mono]
    exact h.tests i hi (turn f) hf
  general i hi L hl hz := by
    apply scalar.injective
    rw [mapped,map_zero,map_mul act,map_mul act,eta_act,tail_act]
    refine h.general i hi _ (act_span (fun _ he => he) hl) ?_
    intro p q r
    change scalar (L p q r q) = 0
    rw [hz,map_zero]

end
end Harborth.EvenGrid.Exchange
end

/-! ### ExchangeField -/
section
namespace Harborth.EvenGrid.Exchange
open Common Common.Ordered Common.Path Finset Harborth.EvenGrid.Positive Special
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 1200000
open Common.Limits Harborth.Lists.OrderOne.Shift

def extK : Ext a d ≃+* Ext d a :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv (scalar : K a d ≃+* K d a))

theorem ext_inc (p : Polynomial (K a d)) :
    extK (inc p) = inc (p.map scalar.toRingHom) := by
  rw [extK,inc,IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

theorem ext_emb (r : K a d) : extK (emb a d r) = emb d a (scalar r) := by
  change extK (inc (Polynomial.C r)) = _
  rw [ext_inc,Polynomial.map_C]
  rfl

theorem ext_eps : extK (eps (K a d)) = eps (K d a) := by
  rw [eps,ext_inc,Polynomial.map_X]
  rfl

theorem label (t : T a d) : extK (labB t) = labA (side t) := by
  cases t <;> simp [labA,labB,side,ext_eps,ext_emb,sx,uy]

theorem ext_weight (t : T a d) : extK (weight labB t) = weight labA (side t) := by
  unfold weight
  rw [map_prod]
  refine prod_bij' (fun i _ => side i) (fun i _ => side.symm i) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp_all
  · intro i hi
    exact mem_erase.mpr ⟨fun h => (mem_erase.mp hi).1 (side.symm_apply_eq.mp h),mem_univ _⟩
  · intros; exact side.symm_apply_apply _
  · intros; exact side.apply_symm_apply _
  · intros; rw [map_inv₀,map_add,label,label]

theorem ext_wp (p : A a) :
    extK (weight (emb a d ∘ s) p) = weight (emb d a ∘ u) p := by
  simp only [weight,Function.comp_apply,map_prod,map_inv₀,map_add,ext_emb,sx]

theorem ext_wq (q : A d) :
    extK (weight (emb a d ∘ u) q) = weight (emb d a ∘ s) q := by
  simp only [weight,Function.comp_apply,map_prod,map_inv₀,map_add,ext_emb,uy]

def bx : Box a d j ≃ Box d a j where
  toFun i := (i.2.1,i.1,finCongr (Nat.add_comm a d) i.2.2)
  invFun i := (i.2.1,i.1,finCongr (Nat.add_comm d a) i.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def tx : Tests a d j ≃ Tests d a j where
  toFun i := (i.2.1,i.1,finCongr (Nat.add_comm a d) i.2.2)
  invFun i := (i.2.1,i.1,finCongr (Nat.add_comm d a) i.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

end
end Harborth.EvenGrid.Exchange
end

/-! ### ExchangeMatrix -/
section
namespace Harborth.EvenGrid.Exchange
open Common Common.Ordered Common.Path Finset Harborth.EvenGrid.Positive Special
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 1200000
open Common.Limits Harborth.Lists.OrderOne.Shift

theorem mat_flip (D : B1 a d) (h : Tests a d j) (i : Box a d j) :
    extK (Special.mat labB D j h i) = Special.mat labA (graph D) j (tx h) (bx i) := by
  simp only [Special.mat,Matrix.of_apply,map_sum,map_mul,map_pow,ext_wp,ext_wq,ext_weight,
    ext_emb,sx,uy,sf,label]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
  rw [← (side : T a d ≃ T d a).sum_comp]
  refine sum_congr rfl fun t _ => ?_
  have cycle : (graph D).R (.inl (q,p)) (.inr (side t)) = D.R (.inl (p,q)) (.inr t) := by
    cases t <;> rfl
  rw [cycle]
  simp only [tx,bx,Equiv.coe_fn_mk,finCongr_apply,Fin.val_cast]
  ring

theorem eq_flip (r : A d × Fin (a-j)) (i : Box a d j) :
    extK (eqB labB j r i) = eqA labA j r (bx i) := by
  simp only [eqB,eqA,Matrix.of_apply,bx,Equiv.coe_fn_mk,apply_ite extK,map_mul,map_pow,
    ext_emb,uy,label,map_zero,finCongr_apply,Fin.val_cast]
  rfl

theorem rhs_flip (h : Tests a d j) (r : Fin (d+j) × A a) :
    extK (rhsB' labB j h r) = rhsA' labA j (tx h) r := by
  simp only [rhsB',rhsA',Matrix.of_apply,tx,Equiv.coe_fn_mk,apply_ite extK,map_mul,map_pow,
    ext_emb,sx,label,map_zero,finCongr_apply,Fin.val_cast]
  rfl

end
end Harborth.EvenGrid.Exchange
end

/-! ### ExchangeLimit -/
section
namespace Harborth.EvenGrid.Exchange
open Common Common.Ordered Common.Path Finset Harborth.EvenGrid.Positive Special
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 1200000
open Common.Limits Harborth.Lists.OrderOne.Shift

variable {D : B1 a d}

def vec (f : Vec a d j) : Vec d a j := fun i => extK (f (bx.symm i))

theorem vec_mem {f : Vec a d j} (h : f ∈ specB D j) : vec f ∈ specA (graph D) j := by
  obtain ⟨h0,c,hc⟩ := h
  refine ⟨LinearMap.mem_ker.mpr ?_,fun i => extK (c i),?_⟩
  · funext r
    have e := congrArg extK (congrFun (LinearMap.mem_ker.mp h0) r)
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Pi.zero_apply,
      map_sum,map_mul,eq_flip,map_zero] at e ⊢
    rw [← (bx : Box a d j ≃ Box d a j).sum_comp]
    simpa only [vec,Equiv.symm_apply_apply] using e
  · funext u
    obtain ⟨t,rfl⟩ := (tx : Tests a d j ≃ Tests d a j).surjective u
    have e := congrArg extK (congrFun hc t)
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,map_sum,map_mul,
      rhs_flip,mat_flip] at e ⊢
    conv_rhs => rw [← (bx : Box a d j ≃ Box d a j).sum_comp]
    simpa only [vec,Equiv.symm_apply_apply] using e

def small (f : Small a d j) : Small d a j := fun i => scalar (f (bx.symm i))

theorem small_mem {f : Small a d j} (h : f ∈ limB D j) : small f ∈ limA (graph D) j := by
  obtain ⟨p,⟨v,hv,hp⟩,hc⟩ := h
  refine ⟨fun i => (p (bx.symm i)).map scalar.toRingHom,⟨vec v,vec_mem hv,?_⟩,?_⟩
  · funext i
    have e := congrArg extK (congrFun hp (bx.symm i))
    change extK (eps (K a d) ^ min i.2.2.val d * v (bx.symm i)) =
      extK (inc (p (bx.symm i))) at e
    rw [map_mul,map_pow,ext_eps,ext_inc] at e
    exact e
  · intro i
    rw [Polynomial.coeff_map,hc]
    rfl

def forward (x : ↥(limB D j)) : ↥(limA (graph D) j) := ⟨small x.val,small_mem x.property⟩

theorem forward_inj : Function.Injective (forward (D:=D) (j:=j)) := by
  intro x y h
  apply Subtype.ext
  funext i
  have e := congrFun (congrArg Subtype.val h) (bx i)
  change scalar (x.val (bx.symm (bx i))) = scalar (y.val (bx.symm (bx i))) at e
  exact scalar.injective e

end
end Harborth.EvenGrid.Exchange
end

/-! ### Exchange -/
section
namespace Harborth.EvenGrid.Exchange
open Common Common.Ordered Common.Path Finset Harborth.EvenGrid.Positive Special
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 1200000

variable {D : B1 a d}

def carry (L : ↥(limA (graph D) j) →ₗ[K d a] Slot d a) :
    ↥(limB D j) →ₗ[K a d] Slot a d where
  toFun x := act.symm (L (forward x))
  map_add' x y := by
    have e : forward (x + y) = forward x + forward y := by
      apply Subtype.ext
      funext i
      exact map_add scalar _ _
    rw [e,map_add,map_add]
  map_smul' c x := by
    have e : forward (c • x) = scalar c • forward x := by
      apply Subtype.ext
      funext i
      exact map_mul scalar c _
    apply act.injective
    rw [e,map_smul,RingHom.id_apply,act_smul,RingEquiv.apply_symm_apply,
      RingEquiv.apply_symm_apply]

def level (j : Level a d) : Level d a := ⟨j.val,by rw [min_comm]; exact j.property⟩

theorem top_inj (A : ALifts D) (hd : 0 < d) (j : Level a d) :
    Function.Injective (A.eA j j.val) := by
  intro x y h
  have e := A.topA j (x-y)
  rw [map_sub,h,sub_self] at e
  exact sub_eq_zero.mp (Subtype.ext (read_A (x-y).property hd e.symm))

def build (ha : 0 < a) (A : ALifts (graph D)) : BLifts D where
  eB j i := carry (A.eA (level j) i)
  shapeB j i hi x := back_span (fun _ he => he) (A.shapeA (level j) i hi (forward x))
  topB j := fun _ _ h => forward_inj (top_inj A ha (level j) (act.symm.injective h))
  readyB j x := ready (A.readyA (level j) (forward x))

end
end Harborth.EvenGrid.Exchange

namespace Harborth.EvenGrid.Positive
open Common
variable {a d : ℕ}

theorem exchange (make : ∀ {a d}, 2 ≤ a → 2 ≤ d → ∀ D : B1 a d, Nonempty (ALifts D))
    (ha : 2 ≤ a) (hd : 2 ≤ d) (D : B1 a d) : Nonempty (BLifts D) := by
  obtain ⟨A⟩ := make hd ha (Exchange.graph D)
  exact ⟨Exchange.build (by omega) A⟩

end Harborth.EvenGrid.Positive
end

/-! ### DualBase -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K A s u)
open Harborth.EvenGrid.Exchange (scalar)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 1000000

abbrev dual (G : B1 a b) : B1 b a := Exchange.graph G

def swapPerm : Fin 4 ≃ Fin 4 :=
  ⟨![1,0,3,2],![1,0,3,2],by intro i;fin_cases i <;> rfl,by intro i;fin_cases i <;> rfl⟩

def swap : Poly a b ≃+* Poly b a :=
  (mapEquiv (Fin 4) scalar).trans (renameEquiv (K b a) swapPerm).toRingEquiv

theorem swap_X (i : Fin 4) : swap (X i : Poly a b) = X (swapPerm i) := by
  simp [swap]

theorem swap_smul (c : K a b) (f : Poly a b) : swap (c • f) = scalar c • swap f := by
  simp [swap,smul_eq_C_mul]

theorem swap_mono (i j s t : ℕ) : swap (mono i j s t : Poly a b) = mono j i t s := by
  simp only [mono,map_mul,map_pow,swap_X]
  change (X 1 : Poly b a) ^ i * X 0 ^ j * X 3 ^ s * X 2 ^ t = _
  ac_rfl

theorem swap_xi : swap (xi : Poly a b) = eta := by rw [xi,map_add,swap_X,swap_X];rfl
theorem swap_eta : swap (eta : Poly a b) = xi := by rw [eta,map_add,swap_X,swap_X];rfl
theorem swap_wz : swap (wz : Poly a b) = wz := by
  change swap (xi * eta : Poly a b) = xi * eta
  rw [map_mul,swap_xi,swap_eta,mul_comm]

theorem swap_rev (f : Poly a b) : swap (rev f) = rev (swap f) := by
  induction f using by_mono with
  | h => rw [rev_mono,swap_mono,swap_mono,rev_mono]
  | z => simp [rev]
  | add _ _ i j => simp only [rev,map_add] at *; rw [i,j]
  | scale _ _ i => simp only [rev,map_smul,swap_smul] at *; rw [i]

theorem span_swap {P Q : Pred} {f : Poly a b} (hf : f ∈ span a b P)
    (h : ∀ i j s t, P i j s t → Q j i t s) : swap f ∈ span b a Q := by
  induction hf using Submodule.span_induction with
  | mem f m =>
    obtain ⟨i,j,s,t,p,rfl⟩ := m
    rw [swap_mono]
    exact mono_mem (h _ _ _ _ p)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ i j => rw [map_add];exact Submodule.add_mem _ i j
  | smul c _ _ i => rw [swap_smul];exact Submodule.smul_mem _ _ i

theorem swap_diag (f : Poly a b) : swap (diag f) = diag (swap f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [diag,swap]
  | add f g ih ik => simp only [diag,map_add] at *; rw [ih,ik]
  | mul_X f i ih =>
    simp only [diag,map_mul,rename_X,swap_X] at *
    rw [ih]
    fin_cases i <;> rfl

theorem tab_swap (f : Poly a b) : tab (swap f) = Exchange.act (tab f) := by
  induction f using by_mono with
  | h => rw [swap_mono,tab_mono,tab_mono,Exchange.act_mono]; rfl
  | z => simp
  | add _ _ i j => simp only [map_add,i,j]
  | scale _ _ i => rw [swap_smul,map_smul,map_smul,Exchange.act_smul,i]

theorem M_swap (G : B1 a b) (f : Poly a b) :
    M (dual G) (swap f) = scalar (M G f) := by
  change Positive.M (dual G) (tab (swap f)) = scalar (Positive.M G (tab f))
  rw [tab_swap,Exchange.mapped]

theorem vanish_swap {G : B1 a b} {f : Poly a b} (h : Vanish G f) :
    Vanish (dual G) (swap f) := by
  rw [Vanish,tab_swap]
  intro p i r q hq hr hG
  change scalar (tab f i p q r) = 0
  rw [h i p q r hr hq hG,map_zero]

end
end Harborth.EvenGrid.Inject
end

/-! ### DualTail -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K A s u)
open Harborth.EvenGrid.Exchange (scalar)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 1000000

variable {G : B1 a b} {T : Tail a b} {J : Poly a b}

theorem swap_test {P Q : Pred} {f : Poly a b}
    (h : ∀ E ∈ span a b P, M G (wz * f * E) = 0)
    (hp : ∀ i j s t, Q i j s t → P j i t s) :
    ∀ E ∈ span b a Q, M (dual G) (wz * swap f * E) = 0 := by
  intro E he
  apply span_test he
  intro i j s t q
  have e := congrArg scalar (h (mono j i t s) (mono_mem (hp _ _ _ _ q)))
  rw [← M_swap,map_mul swap,map_mul swap,swap_wz,swap_mono,map_zero] at e
  exact e

def swapT (T : Tail a b) : Tail b a where
  e i := swap (T.e i)
  r i := swap (T.r i)
  recurs i := by
    have pv : swap (v : Poly a b) = v := by
      rw [v,map_mul swap,swap_X,swap_X,mul_comm];rfl
    rw [T.recurs i,map_add,map_mul swap,pv]
  finite := by
    obtain ⟨n,h⟩ := T.finite
    exact ⟨n,fun i hi => by rw [h i hi,map_zero]⟩

theorem swap_dvd (h : eta ∣ swap J) : xi ∣ J := by
  rw [← swap_xi] at h
  simpa only [RingEquiv.symm_apply_apply] using map_dvd swap.symm h

theorem exchange (H : PositiveX (dual G) (swapT T)) : PositiveY G T := by
  intro i x y s t h
  apply scalar.injective
  rw [← M_swap,map_zero,map_mul swap,map_mul swap,swap_eta,swap_mono]
  exact H i y x t s h

theorem Regular.swap (h : Regular G T) : Regular (dual G) (swapT T) :=
  ⟨fun i => span_swap (h.size i) (by unfold dim; intros; omega),
    fun i => swap_test (h.van i) (by unfold tbox; intros; omega)⟩

theorem Strong.swap (h : Strong G T) : Strong (dual G) (swapT T) :=
  ⟨fun i => span_swap (h.size i) (by unfold dim; intros; omega),
    fun i => swap_test (h.van i) (by unfold ordinary; intros; omega)⟩

theorem swap_center (T : Tail a b) (J : Poly a b) :
    swap (center T J) = center (swapT T) (swap J) := by
  rw [center,map_add,map_add,swap_rev]
  rfl

end
end Harborth.EvenGrid.Inject
end

/-! ### DualReady -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K A s u)
open Harborth.EvenGrid.Exchange (scalar)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 1000000

variable {G : B1 a b} {T : Tail a b} {J : Poly a b}

def Prepared (G : B1 a b) (J : Poly a b) : Prop :=
  ∃ T T', Ready G T J ∧ Ready (dual G) (swapT T') (swap J) ∧
    (∀ i, 0 < i → T.r i = T'.r i)

theorem Core.swap (h : Core G T J) : Core (dual G) (swapT T) (Inject.swap J) := by
  refine ⟨h.toRegular.swap,?_,?_,vanish_swap h.vanJ⟩
  · rw [← swap_center]
    exact span_swap h.cen (by intros; omega)
  · rw [← swap_rev,h.sym]

theorem Next.swap (h : Next G T J) : Next (dual G) (swapT T) (Inject.swap J) := by
  refine ⟨h.toStrong.swap,?_,?_,vanish_swap h.vanJ⟩
  · rw [← swap_center]
    exact span_swap h.cen (by intros; omega)
  · rw [← swap_rev,h.sym]

end
end Harborth.EvenGrid.Inject
end

/-! ### DualMiddle -/
section
namespace Harborth.EvenGrid.Exchange
open Common Common.Ordered Finset Grid
noncomputable section
variable {a b : ℕ} {G : B1 a b} {L : Slot a b}
set_option maxHeartbeats 430000

theorem target_act (G : B1 a b) (L : Slot a b) :
    scalar (Grid.target G L) = Grid.target (Inject.dual G) (act L) := by
  change scalar (viaSum G (rev L)) = viaSum (graph G) (rev (act L))
  simp only [viaSum,map_sum,map_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun r _ => ?_
  have via : scalar (Path.via G p q r t : K a b) = Path.via (graph G) q p t r := by
    rw [Path.via,map_add,sf,sf,add_comm]
    rfl
  have x (p : A a) : scalar (weight (s (d:=b)) p) = weight (u (a:=b)) p := by
    simp only [weight,map_prod,map_inv₀,map_add,sx]
  have y (q : A b) : scalar (weight (u (a:=a)) q) = weight (s (d:=a)) q := by
    simp only [weight,map_prod,map_inv₀,map_add,uy]
  rw [via,x,x,y,y,mul_comm (weight (u (a:=b)) p),mul_right_comm _ (weight (u (a:=b)) r) (weight (s (d:=a)) t)]
  rfl

theorem form_act_rev (G : B1 a b) (J L : Slot a b) :
    Grid.form (Inject.dual G) (act (rev L)) (act (rev J)) = scalar (Grid.form G J L) := by
  change Grid.target (Inject.dual G) (wz b a * act (rev L) * rev (act (rev J))) =
    scalar (Grid.target G (wz a b * J * rev L))
  rw [target_act,map_mul act,map_mul act,wz_act,mul_right_comm]
  rfl

theorem rev_fringe (h : L ∈ BSpace a b) : act (rev L) ∈ ASpace b a := by
  have g : rev L ∈ spanOf (fun e => fringeB a b e.flip) := rev_span h
  exact act_span (by simp only [fringeA,fringeB,turn,Path.Powers.flip]; intros; omega) g

theorem pull_test {Y : Slot b a} (hy : Y ∈ (coreSpace b a ⊔ ASpace b a : Space b a)) :
    rev (act.symm Y) ∈ (coreSpace a b ⊔ BSpace a b : Space a b) := by
  obtain ⟨j,hj,k,hk,rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add act.symm]
  change rev (act.symm j) + rev (act.symm k) ∈ (coreSpace a b ⊔ BSpace a b : Space a b)
  apply Submodule.add_mem_sup
  · apply rev_span
    exact back_span (by simp only [core,turn,Path.Powers.flip]; intros; omega) hj
  · apply rev_span
    exact back_span (by simp only [fringeA,fringeB,turn,Path.Powers.flip]; intros; omega) hk

theorem perptest {X : Space a b}
    {B : Slot a b →ₗ[K a b] Slot a b →ₗ[K a b] K a b} (h : ∀ Y ∈ X, B L Y = 0) :
    L ∈ Grid.perp B X := h

theorem against (h : L ∈ middleB G) (Y : Slot b a) (hy : Y ∈ (coreSpace b a ⊔ ASpace b a : Space b a)) :
    Grid.form (Inject.dual G) (act (rev L)) Y = 0 := by
  have z : ∀ X ∈ (coreSpace a b ⊔ BSpace a b : Space a b), Grid.form G X L = 0 := h.2
  have hz := z _ (pull_test hy)
  have h' := form_act_rev G (rev (act.symm Y)) L
  rw [hz,map_zero,show rev (rev (act.symm Y)) = act.symm Y from rfl,
    RingEquiv.apply_symm_apply] at h'
  exact h'

theorem rev_middleB (h : L ∈ middleB G) :
    act (rev L) ∈ (ASpace b a ⊓ Grid.perp (Grid.form (Inject.dual G))
      (coreSpace b a ⊔ ASpace b a) : Space b a) := by
  exact Submodule.mem_inf.mpr ⟨rev_fringe h.1,perptest (against h)⟩

end
end Harborth.EvenGrid.Exchange
end

/-! ### BridgeInput -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common Finset
noncomputable section
variable {a b j i : ℕ} {G : B1 a b} {T U V : Tail a b} {D : Poly a b}
set_option maxHeartbeats 1000000

structure Input (G : B1 a b) (D : Poly a b) (U V : Tail a b) (X Y : Poly a b) : Prop where
  left : Row G (gapA a b) (capA a b) U X
  right : Row G (gapB a b) (capB a b) V Y
  cen : D + (U.r 0 + rev (V.r 0)) ∈ central a b
  bounds : D ∈ span a b (capA a b)
  gone : Vanish G D
  alt : diag D = 0
  edge : D + U.r 0 ∈ edgeSpace G
  other : rev D + V.r 0 ∈ span a b (fun _ _ s t => s<a ∧ t<b)
  test : M G (wz * D * Y) = 0

def Both (G : B1 a b) (D : Poly a b) (U V : Tail a b) (X Y : Poly a b) :=
  Input G D U V X Y ∧ Input (dual G) (swap (rev D)) (swapT V) (swapT U) (swap Y) (swap X)

end
end Harborth.EvenGrid.Inject
end

/-! ### BridgeCenter -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common Finset
noncomputable section
variable {a b j i : ℕ} {G : B1 a b} {T U V : Tail a b} {D : Poly a b}
set_option maxHeartbeats 1000000

def CentralPiece (G : B1 a b) (P : Poly a b) : Prop :=
  P ∈ central a b ∧ P ∈ span a b (capA a b) ∧ P ∈ edgeSpace G

theorem central_table {L : Ordered.Slot a b} (hl : L ∈ Grid.center G) :
    ∃ C : Poly a b, tab C = L ∧ CentralPiece G C ∧ CentralPiece (dual G) (swap (rev C)) := by
  obtain ⟨m,hm,r,hr,rfl⟩ := Submodule.mem_sup.mp hl
  obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hm
  obtain ⟨P,hP,eP⟩ := from_table hp
  obtain ⟨Q,hQ,eQ⟩ := from_table (show q ∈ Grid.ASpace a b from hq.1)
  obtain ⟨R,hR,eR⟩ := from_table (show r ∈ Grid.BSpace a b from hr.1)
  refine ⟨P+Q+R,by rw [map_add,map_add,eP,eQ,eR],?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · unfold central
      exact Submodule.add_mem _ (Submodule.add_mem _ (span_mono (by simp only [Grid.core];intros;omega) hP)
        (span_mono (by simp only [Grid.fringeA];intros;omega) hQ))
        (span_mono (by simp only [Grid.fringeB];intros;omega) hR)
    · exact Submodule.add_mem _ (Submodule.add_mem _ (span_mono (by simp only [Grid.core,capA];intros;omega) hP)
        (span_mono (by simp only [Grid.fringeA,capA];intros;omega) hQ))
        (span_mono (by simp only [Grid.fringeB,capA];intros;omega) hR)
    · refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left ?_)
        (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_left ?_)
      · exact span_mono (by simp only [Grid.core];intros;omega) hP
      · change tab Q ∈ weakA G
        rw [eQ]
        exact ⟨hq.1, fun L hL => hq.2 L (Submodule.mem_sup_left hL)⟩
      · exact span_mono (by simp only [Grid.fringeB];intros;omega) hR
  · have aux {P : Pred} {f : Poly a b} (h : f ∈ span a b P) :
        swap (rev f) ∈ span b a (fun x y s t => P t s y x) :=
      span_swap (span_rev (Q:=fun x y s t => P s t x y) h (by intros;assumption)) (by intros;assumption)
    have hp' := aux hP
    have hq' := aux hQ
    have hr' := aux hR
    simp only [rev,map_add]
    change CentralPiece _ (swap (rev P) + swap (rev Q) + swap (rev R))
    refine ⟨?_,?_,?_⟩
    · unfold central
      exact Submodule.add_mem _ (Submodule.add_mem _ (span_mono (by simp only [Grid.core];intros;omega) hp')
        (span_mono (by simp only [Grid.fringeA];intros;omega) hq'))
        (span_mono (by simp only [Grid.fringeB];intros;omega) hr')
    · exact Submodule.add_mem _ (Submodule.add_mem _ (span_mono (by simp only [Grid.core,capA];intros;omega) hp')
        (span_mono (by simp only [Grid.fringeA,capA];intros;omega) hq'))
        (span_mono (by simp only [Grid.fringeB,capA];intros;omega) hr')
    · refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left ?_)
        (Submodule.mem_sup_left ?_)) (Submodule.mem_sup_right ?_)
      · exact span_mono (by simp only [Grid.core];intros;omega) hp'
      · exact span_mono (by simp only [Grid.fringeA];intros;omega) hq'
      · change tab (swap (rev R)) ∈ weakA (dual G)
        rw [tab_swap,tab_rev,eR]
        exact Exchange.rev_middleB hr

end
end Harborth.EvenGrid.Inject
end

/-! ### BridgeMake -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common Finset
noncomputable section
variable {a b j i : ℕ} {G : B1 a b} {T U V : Tail a b} {D : Poly a b}
set_option maxHeartbeats 1000000

variable {C X Y : Poly a b}
theorem build_input (ha : 2 ≤ a) (hb : 2 ≤ b)
    (A : Row G (gapA a b) (capA a b) U X) (B : Row G (gapB a b) (capB a b) V Y)
    (mid : CentralPiece G C) (eq : D = C + (X + rev Y))
    (gone : Vanish G D) (di : ∀ i p, tab D i p i p = 0) (test : M G (wz * D * Y) = 0) :
    Input G D U V X Y := by
  have bnd : D ∈ span a b (capA a b) := by
    rw [eq]
    exact Submodule.add_mem _ mid.2.1 (Submodule.add_mem _ A.caps
      (span_rev B.caps (by unfold capA capB; intros;omega)))
  refine ⟨A,B,?_,bnd,gone,diag_of_grid ha hb (span_mono (by unfold capA;intros;omega) bnd) di,
    ?_,?_,test⟩
  · rw [show D + (U.r 0 + rev (V.r 0)) = C + (U.r 0 + X) + rev (V.r 0 + Y) by
          rw [eq];simp only [rev,map_add];ac_rfl]
    unfold central
    exact Submodule.add_mem _ (Submodule.add_mem _ mid.1
      (span_mono (by unfold gapA;intros;omega) A.diff))
      (span_rev B.diff (by unfold gapB;intros;omega))
  · rw [show D + U.r 0 = C + ((U.r 0 + X) + rev Y) by rw [eq];ac_rfl]
    exact Submodule.add_mem _ mid.2.2 (Submodule.mem_sup_left (Submodule.add_mem _
      (span_mono (by unfold gapA;intros;omega) A.diff)
      (span_rev B.source (by intros;omega))))
  · have radd (f g : Poly a b) : rev (f+g) = rev f + rev g := map_add _ _ _
    rw [show rev D + V.r 0 = rev C + rev X + (V.r 0 + Y) by
          rw [eq,radd,radd,rev_rev];ac_rfl]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (span_rev mid.1 (by intros;omega)) (span_rev A.source (by intros;omega)))
      (span_mono (by unfold gapB;intros;omega) B.diff)

theorem swap_row {R P S Q : Pred} (h : Row G R P U X)
    (r : ∀ x y s t, R x y s t → S y x t s)
    (p : ∀ x y s t, P x y s t → Q y x t s) :
    Row (dual G) S Q (swapT U) (swap X) := by
  refine ⟨h.reg.swap,fun i hi => span_swap (h.edge i hi) (by unfold rim;intros;omega),?_,
    span_swap h.caps p,span_swap h.bound p,span_swap h.source (by intros;omega)⟩
  change swap (U.r 0) + swap X ∈ _
  rw [← map_add]
  exact span_swap h.diff r

end
end Harborth.EvenGrid.Inject
end

/-! ### BridgeBoth -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common Finset
noncomputable section
variable {a b j i : ℕ} {G : B1 a b} {T U V : Tail a b} {D : Poly a b}
set_option maxHeartbeats 1000000

variable {C X Y : Poly a b}
theorem build_both (ha : 2 ≤ a) (hb : 2 ≤ b)
    (A : Row G (gapA a b) (capA a b) U X) (B : Row G (gapB a b) (capB a b) V Y)
    (mid : CentralPiece G C) (mid' : CentralPiece (dual G) (swap (rev C)))
    (eq : D = C + (X + rev Y))
    (gone : Vanish G D) (di : ∀ i p, tab D i p i p = 0)
    (test : Grid.form G (tab D) (Ordered.rev (tab Y)) = 0)
    (other : Grid.form G (tab X) (tab D) = 0) : Both G D U V X Y := by
  constructor
  · apply build_input ha hb A B mid eq gone di
    change Positive.M G (tab _) = 0
    rw [map_mul tab,map_mul tab,tab_wz]
    rw [← Positive.via] at test
    exact test
  · apply build_input hb ha
      (swap_row B (by unfold gapA gapB;intros;omega) (by unfold capA capB;intros;omega))
      (swap_row A (by unfold gapA gapB;intros;omega) (by unfold capA capB;intros;omega)) mid'
    · have radd (f g : Poly a b) : rev (f+g) = rev f + rev g := map_add _ _ _
      rw [eq,radd,radd,rev_rev,map_add,map_add,swap_rev X,add_comm (rev (swap X))]
    · apply vanish_swap
      intro i p q r hp hi e
      rw [tab_rev]
      apply gone q r i p hp.symm hi.symm
      rw [← e]
      exact G.separate _ _ (by simp [Common.ends,hp,hi])
    · intro i p
      rw [tab_swap,tab_rev]
      change Exchange.scalar (tab D p i p i) = 0
      rw [di,map_zero]
    · rw [← swap_wz,← map_mul swap,← map_mul swap,M_swap]
      change Exchange.scalar (Positive.M G (tab _)) = 0
      rw [map_mul tab,map_mul tab,tab_wz,tab_rev,mul_right_comm,Positive.via,other,map_zero]

end
end Harborth.EvenGrid.Inject
end
