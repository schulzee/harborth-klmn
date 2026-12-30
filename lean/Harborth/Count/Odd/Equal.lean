import Mathlib
import Harborth.Tools.Formula
import Harborth.Tools.Detectors
import Harborth.Tools.Balanced
import Harborth.Tools.Moments
import Harborth.Tables.Cycles
import Harborth.UpperBound.Placement
import Harborth.UpperBound.GeneralPosition
import Harborth.UpperBound.Segments
import Harborth.UpperBound.AffineArcs
import Harborth.Tables.Field
import Harborth.OneGrid.Systems.Systems
import Harborth.Count.Odd.Division
import Harborth.Count.Odd.Mixed

/-!
# The count for an odd grid and an odd third part: Equal
Paper: Section `sec:count`, Proposition `prop:redfirst`.
Parts: Quotient, Read, Equal, Diff, Join, Final, Chain. Last result: `direct_rank`.
-/

/-! ### Quotient -/
section
namespace Harborth.OddGrid.Mixed
open Module Harborth.Lists.Positive.Filtration
open Harborth.EvenGrid (drop_ker atNodes)
noncomputable section
variable {a h d j i : ℕ} {Z : Type} [Field Z] [CharP Z 2]
variable (φ : K a h →+* Z) (B : B1 a h (2*d+1)) (u : O d → Z)

def traceA (Z : Type) [Field Z] (a h j : ℕ) :=
  traceMap Z j (show a+1+h = a+h+1 by omega)
def traceB (Z : Type) [Field Z] (a h j : ℕ) :=
  traceMap Z j (show a+(h+1) = a+h+1 by omega)
def imageA (j i : ℕ) :=
  LinearMap.range ((atNodes u (traceA Z a h j)).domRestrict (space u (localA φ B j) i))
def imageB (j i : ℕ) :=
  LinearMap.range ((atNodes u (traceB Z a h j)).domRestrict (space u (localB φ B j) i))

theorem rest (hu : Function.Injective u) (hi : i ≤ 2*d+1) :
    dimA φ B u j i + dimB φ B u j i ≤
      (finrank Z ↥(imageA φ B u j i ⊔ imageB φ B u j i):ℤ) +
      finrank Z ↥(imageA φ B u j i ⊓ imageB φ B u j i) +
      (dimA φ B u (j+1) i + dimB φ B u (j+1) i) := by
  have ia : Function.Injective (shift Z (a+1) h (a+h+1) j) := shift_inj φ (by omega) (by omega)
  have ib : Function.Injective (shift Z a (h+1) (a+h+1) j) := shift_inj φ (by omega) (by omega)
  have a₁ := drop_ker hu hi (localA φ B j) (localA φ B (j+1))
    _ (traceA Z a h j) ia (division (by omega) ia) (fun _ _ z => shift_localA φ z)
  have b₁ := drop_ker hu hi (localB φ B j) (localB φ B (j+1))
    _ (traceB Z a h j) ib (division (by omega) ib) (fun _ _ z => shift_localB φ z)
  have a₂ := ((atNodes u (traceA Z a h j)).domRestrict (space u (localA φ B j) i)).finrank_range_add_finrank_ker
  have b₂ := ((atNodes u (traceB Z a h j)).domRestrict (space u (localB φ B j) i)).finrank_range_add_finrank_ker
  have e := Submodule.finrank_sup_add_finrank_inf_eq (imageA φ B u j i) (imageB φ B u j i)
  unfold imageA imageB at e ⊢
  unfold dimA dimB
  unfold D at a₁ b₁ ⊢
  zify at a₂ b₂ e
  linarith! only [a₂,b₂,e,a₁,b₁]

end
end Harborth.OddGrid.Mixed
end

/-! ### Read -/
section
open Harborth.EvenGrid (atNodes)
namespace Harborth.OddGrid.Mixed
open Harborth.EvenGrid.TraceSystem
open Finset Polynomial Harborth.Lists.Positive.Filtration
noncomputable section
variable {a d n t j l m : ℕ} (w : Fin n → K a d)
def read (j : ℕ) : Vec (a+d+1) n t (K a d) →ₗ[K a d] (Fin n → Trace (a+d+1) j → K a d) where
  toFun v c z := ∑ m : Fin t, (v (.inl (z.2,m))).coeff z.1.val * w c ^ m.val
  map_add' := by intros; funext c z; simp [add_mul,sum_add_distrib]
  map_smul' := by intros; funext c z; simp [mul_sum,mul_assoc]

variable (hs : l+m = a+d+1)
theorem coeff_front (f : Block l m (a+d+1) j → (K a d)[X]) (h : Fin (a+d+1)) (m : Fin t) (z : Fin (a+d+1-1-2*j)) :
    (OddGrid.Mixed.front t f (h,m)).coeff z.val =
    ∑ i, if collapse (j:=j) hs i = (z,h) then (f i).coeff m.val else 0 := by
  simp only [OddGrid.Mixed.front,finsetSum_coeff]
  apply sum_congr rfl
  intro i _
  by_cases g : i.2.2 = h
  · simp only [g,if_true,coeff_C_mul,coeff_X_pow,Prod.ext_iff,collapse]
    simp [← Fin.val_inj,eq_comm]
  simp [g,collapse]

theorem read_lift (o : Bool) {f : Block l m (a+d+1) j → (K a d)[X]} (hf : f ∈ Harborth.Lists.Positive.Filtration.box (K a d) _ t)
    (aux : Right (a+d+1) n t → O a → O d → K a d) :
    OddGrid.Mixed.read w j (OddGrid.Mixed.lift o t f aux) = atNodes w (traceMap (K a d) j hs) f := by
  funext c z
  have e (i : Block l m (a+d+1) j) : (f i).eval (w c) = ∑ m : Fin t, (f i).coeff m.val * w c ^ m.val :=
    eval_eq_sum_degreeLTEquiv (mem_degreeLT.mpr (mem_box.mp hf i)) (w c)
  change ∑ m : Fin t, (OddGrid.Mixed.front t f (z.2,m)).coeff z.1.val * w c ^ m.val =
    traceMap (K a d) j hs (ev (w c) f) z
  simp only [OddGrid.Mixed.coeff_front (j:=j) hs,traceMap,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,ev_apply,e,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases g : collapse (j:=j) hs i = z
  · simp [g]
  simp [g,Ne.symm g,Pi.single_apply]

end
end Harborth.OddGrid.Mixed
end

/-! ### Equal -/
section
open Harborth.EvenGrid (atNodes recover)
open Harborth.Common (A weight)
namespace Harborth.OddGrid.Mixed
open Harborth.EvenGrid.TraceSystem
open Finset Polynomial Harborth.Lists.Positive.Filtration
noncomputable section
variable {a d n t j l m : ℕ} {w : Fin n → K a d}
theorem front_short (hs : l+m ≤ a+d+1-2*j) (f : OddGrid.Mixed.PolyBox l m a d) (i : Left (a+d+1) t) :
    (OddGrid.Mixed.front t f i).degree < ↑(a+d+1-1-2*j) := by
  rw [← mem_degreeLT]
  apply Submodule.sum_mem
  intro r _
  split
  · rw [mem_degreeLT]
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by norm_cast; omega)
  exact Submodule.zero_mem _

theorem equal_front (hj : j ≤ min a d) (hy : Function.Injective w) (ht : t ≤ n)
    {f : OddGrid.Mixed.PolyBox (a+1-j) (d-j) a d} {g : OddGrid.Mixed.PolyBox (a-j) (d+1-j) a d} (hf : f ∈ Harborth.Lists.Positive.Filtration.box (K a d) _ t)
    (hg : g ∈ Harborth.Lists.Positive.Filtration.box (K a d) _ t)
    (eq : atNodes w (traceA (K a d) a d j) f = atNodes w (traceB (K a d) a d j) g)
    (i : Left (a+d+1) t) : OddGrid.Mixed.front t f i = OddGrid.Mixed.front t g i := by
  let o : Right (a+d+1) n t → O a → O d → K a d := 0
  have e := (OddGrid.Mixed.read_lift (l:=a+1) (m:=d) (j:=j) w (by omega) true hf o).trans (eq.trans (OddGrid.Mixed.read_lift (l:=a) (m:=d+1) (j:=j) w (by omega) false hg o).symm)
  let F : degreeLT (K a d) (a+d+1-1-2*j) := ⟨OddGrid.Mixed.front t f i,mem_degreeLT.mpr (OddGrid.Mixed.front_short (j:=j) (by omega) f i)⟩
  let G : degreeLT (K a d) (a+d+1-1-2*j) := ⟨OddGrid.Mixed.front t g i,mem_degreeLT.mpr (OddGrid.Mixed.front_short (j:=j) (by omega) g i)⟩
  suffices H : F = G from congrArg Subtype.val H
  apply (degreeLTEquiv _ _).injective
  funext z
  let v (m : Fin t) := (OddGrid.Mixed.front t f (i.1,m)).coeff z.val - (OddGrid.Mixed.front t g (i.1,m)).coeff z.val
  have hz : v = 0 := by
    apply recover hy (by simpa using ht)
    intro c
    simp only [v,sub_mul,sum_sub_distrib,sub_eq_zero]
    exact congrFun (congrFun e c) (z,i.1)
  exact sub_eq_zero.mp (congrFun hz i.2)

def xy (r : T a d) : K a d := node (.inl r)
def nodes (i : A (a+d+1)) : K a d := OddGrid.Mixed.xy (ix a d i)
theorem nodes_inj : Function.Injective (OddGrid.Mixed.nodes (a:=a) (d:=d)) :=
  (independent a d).injective.comp (Sum.inl_injective.comp (ix a d).injective)

variable (B : B1 a d n) (b : Fin n)
abbrev block := cut B
def labels (r : A (a+d+1)) : K a d := lam (ix a d r)
def Qtarget (w : Fin n → K a d) (t : ℕ) := Qspace (OddGrid.Mixed.block B) labels w b OddGrid.Mixed.nodes t
def Ptarget (w : Fin n → K a d) (t : ℕ) := Pspace (OddGrid.Mixed.block B) labels w b OddGrid.Mixed.nodes t

theorem forceAll (nodes : A (a+d+1) → T a d) (hn : Function.Injective nodes) (hk : 3 ≤ a+d+1)
    (W : ℕ → A (a+d+1) → K a d)
    (h₁ : ∀ h < a+d+1, ∀ i, W h i = lam (nodes i)^h * W 0 i)
    (h₂ : ∀ h < a+d+1, ∀ e < a+d+1, ∑ i, weight (fun r => node (.inl (nodes r))) i *
       node (.inl (nodes i))^e * W h i = 0) :
    ∀ h < a+d+1, ∀ i, W h i = 0 := by
  let x (i) := node (.inl (nodes i))
  have hx : Function.Injective x := (independent a d).injective.comp (Sum.inl_injective.comp hn)
  have h := distinguish_any (n:=a+d+1) (by omega) (by omega) hk nodes hn (fun i => weight x i * W 0 i) (by
    intro e h
    rw [← h₂ h.val h.isLt e.val e.isLt]
    refine sum_congr rfl fun i _ => ?_
    rw [h₁ h.val h.isLt]
    unfold x
    ring)
  intro b hb i
  have z := (mul_eq_zero.mp (show weight x i * W 0 i = 0 from congrFun h i)).resolve_left
    (Common.Ordered.weight_nonzero hx i)
  rw [h₁ b hb,z,mul_zero]

theorem zero_front (hk : 3 ≤ a+d+1)
    {v : Vec (a+d+1) n t (K a d)} (hv : v ∈ OddGrid.Mixed.Qtarget B b w t)
    (hz : ∀ i, v (.inl i) = 0) : v = 0 := by
  obtain ⟨hw,hu⟩ := mem_space.mp hv
  funext j
  cases j with
  | inl j => exact hz j
  | inr j =>
    let W (h : ℕ) (r : A (a+d+1)) :=
      if e : h < a+d+1 then (v (.inr (⟨h,e⟩,j.2))).eval (OddGrid.Mixed.nodes r) else 0
    have rel (h : ℕ) (hh : h < a+d+1) (r : A (a+d+1)) :
        W h r = labels r ^ h * W 0 r := by
      have z := (mem_Q (OddGrid.Mixed.block B) labels w b r _).mp (hu r) (⟨h,hh⟩,j.2)
      simpa only [W,dif_pos hh,dif_pos (show 0 < a+d+1 by omega),diff,ev_apply,hz,eval_zero,
        mul_zero,sum_const_zero,zero_add] using z
    have all := forceAll (ix a d) (ix a d).injective hk W rel (by
      intro h hh i hi
      simp only [W,dif_pos hh]
      exact low_mu OddGrid.Mixed.nodes (by omega) OddGrid.Mixed.nodes_inj (mem_box.mp hw (.inr (⟨h,hh⟩,j.2))) _ hi.le)
    apply eq_of_degrees_lt_of_eval_index_eq univ OddGrid.Mixed.nodes_inj.injOn
    · exact lt_of_lt_of_le (mem_box.mp hw _) (by rw [card_univ,Fintype.card_fin];norm_cast;simp only [k];omega)
    · rw [Pi.zero_apply,degree_zero]; exact WithBot.bot_lt_coe _
    intro r _
    simpa only [W,dif_pos j.1.isLt,Pi.zero_apply,eval_zero] using all j.1.val j.1.isLt r

end
end Harborth.OddGrid.Mixed
end

/-! ### Diff -/
section
namespace Harborth.OddGrid.Mixed
open Harborth.EvenGrid.TraceSystem
open Harborth.Common (A weight)
open Harborth.EvenGrid (recover)
open Finset Polynomial Harborth.Lists.Positive.Filtration
noncomputable section
variable {a d n t j l m : ℕ} (B : B1 a d n) (b : Fin n) (w : Fin n → K a d)

theorem labels_weight (r : A (a+d+1)) :
    weight (labels (a:=a) (d:=d)) r = weight lam (ix a d r) := by
  unfold weight
  apply prod_equiv (ix a d)
  · intro i
    simp
  · intros; rfl

theorem diff_eval (o : Bool) {f : OddGrid.Mixed.PolyBox l m a d}
    (hf : f ∈ Harborth.Lists.Positive.Filtration.box (K a d) _ t)
    (aux : Right (a+d+1) n t → O a → O d → K a d)
    (r : A (a+d+1)) (i : Right (a+d+1) n t) :
    diff (OddGrid.Mixed.block B) labels w b r (ev (OddGrid.Mixed.nodes r) (OddGrid.Mixed.lift o t f aux)) i =
      (OddGrid.Mixed.extend o x y (aux i)).eval (OddGrid.Mixed.nodes r) + OddGrid.Mixed.backs B b w f i (OddGrid.Mixed.nodes r) (ix a d r) := by
  rw [diff,add_comm]
  congr 1
  simp only [Harborth.EvenGrid.TraceSystem.coeff,sum_mul,ev_apply,OddGrid.Mixed.lift,Sum.elim_inl]
  rw [sum_comm]
  unfold OddGrid.Mixed.backs xi
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm,← (ix a d).sum_comp]
  refine sum_congr rfl fun p _ => ?_
  rw [← OddGrid.Mixed.front_at w hf,mul_sum,OddGrid.Mixed.labels_weight]
  refine sum_congr rfl fun h _ => ?_
  simp only [OddGrid.Mixed.block,cut,edge,labels,entry]
  ring

theorem front_zeros (hy : Function.Injective w) (ht : t ≤ n)
    {f : OddGrid.Mixed.PolyBox l m a d} (hf : f ∈ Harborth.Lists.Positive.Filtration.box (K a d) _ t)
    (z : K a d) (r : T a d) (h : ∀ c, OddGrid.Mixed.face w f z c r = 0) (m : Fin t) :
    ∑ e : Fin (a+d+1), lam r ^ e.val * (OddGrid.Mixed.front t f (e,m)).eval z = 0 := by
  let V (m : Fin t) := ∑ e : Fin (a+d+1), lam r ^ e.val * (OddGrid.Mixed.front t f (e,m)).eval z
  have hz : V = 0 := by
    apply recover hy (by simpa using ht)
    intro c
    rw [← h c,← OddGrid.Mixed.front_at w hf,Fintype.sum_prod_type]
    simp only [V,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  exact congrFun hz m

def LA (t : ℕ) (f : OddGrid.Mixed.PolyBox l m a d) := OddGrid.Mixed.lift true t f (OddGrid.Mixed.auxA B b w f)
def LB (t : ℕ) (f : OddGrid.Mixed.PolyBox l m a d) := OddGrid.Mixed.lift false t f (OddGrid.Mixed.auxB B b w f)

theorem pA (hj : j ≤ min a d) (ha : 0 < a) (hd : 0 < d) (hk : 3 ≤ a+d+1) (hy : Function.Injective w) (ht : t ≤ n)
    {f : OddGrid.Mixed.PolyBox (a+1-j) (d-j) a d} (hf : f ∈ space w (localA (RingHom.id _) B j) t)
    (r : A (a+d+1)) (p : O a) (hr : ix a d r = .inl p) :
    ev (OddGrid.Mixed.nodes r) (OddGrid.Mixed.LA B b w t f) ∈ LinearMap.ker (P (OddGrid.Mixed.block B) labels w b t r).mulVecLin := by
  rw [mem_P]
  constructor
  · intro m
    simp only [ev_apply,OddGrid.Mixed.LA,OddGrid.Mixed.lift,Sum.elim_inl,labels,OddGrid.Mixed.nodes,hr]
    apply OddGrid.Mixed.front_zeros w hy ht (mem_space.mp hf).1 _ _ _ m
    intro c
    rw [show OddGrid.Mixed.xy (.inl p) = x (h:=d) p from rfl,← OddGrid.Mixed.faceA false (by simp [side]) w f]
    exact sum_eq_zero fun q _ => by
      rw [corner,vanA _ ((mem_space.mp hf).2 c).2,mul_zero]
  · intro i
    rw [OddGrid.Mixed.LA,OddGrid.Mixed.diff_eval B b w true (mem_space.mp hf).1,OddGrid.Mixed.nodes,hr,
      show OddGrid.Mixed.xy (.inl p) = x (h:=d) p from rfl, OddGrid.Mixed.backA B b w hj hd hk hy hf,CharTwo.add_self_eq_zero]

theorem pB (hj : j ≤ min a d) (ha : 0 < a) (hd : 0 < d) (hk : 3 ≤ a+d+1) (hy : Function.Injective w) (ht : t ≤ n)
    {f : OddGrid.Mixed.PolyBox (a-j) (d+1-j) a d} (hf : f ∈ space w (localB (RingHom.id _) B j) t)
    (r : A (a+d+1)) (q : O d) (hr : ix a d r = .inr q) :
    ev (OddGrid.Mixed.nodes r) (OddGrid.Mixed.LB B b w t f) ∈ LinearMap.ker (P (OddGrid.Mixed.block B) labels w b t r).mulVecLin := by
  rw [mem_P]
  constructor
  · intro m
    simp only [ev_apply,OddGrid.Mixed.LB,OddGrid.Mixed.lift,Sum.elim_inl,labels,OddGrid.Mixed.nodes,hr]
    apply OddGrid.Mixed.front_zeros w hy ht (mem_space.mp hf).1 _ _ _ m
    intro c
    rw [show OddGrid.Mixed.xy (.inr q) = y (a:=a) q from rfl,← OddGrid.Mixed.faceB false (by simp [side]) w f]
    exact sum_eq_zero fun p _ => by
      rw [corner,vanB _ ((mem_space.mp hf).2 c).2,mul_zero]
  · intro i
    rw [OddGrid.Mixed.LB,OddGrid.Mixed.diff_eval B b w false (mem_space.mp hf).1,OddGrid.Mixed.nodes,hr,
      show OddGrid.Mixed.xy (.inr q) = y (a:=a) q from rfl, OddGrid.Mixed.backB B b w hj ha hk hy hf,CharTwo.add_self_eq_zero]

end
end Harborth.OddGrid.Mixed
end

/-! ### Join -/
section
namespace Harborth.OddGrid.Mixed
open Harborth.EvenGrid.TraceSystem
open Harborth.Common (A weight)
open Harborth.EvenGrid (recover)
open Finset Polynomial Harborth.Lists.Positive.Filtration Module
noncomputable section
variable {a d n t j l m : ℕ} (B : B1 a d n) (b : Fin n) (w : Fin n → K a d)

theorem p_to_q (r : A (a+d+1)) :
    LinearMap.ker (P (OddGrid.Mixed.block B) labels w b t r).mulVecLin ≤
      LinearMap.ker (Q (OddGrid.Mixed.block B) labels w b t r).mulVecLin := by
  intro v h
  rw [mem_Q]
  intro i
  have z := ((mem_P _ _ _ _ _ _).mp h).2
  rw [z,z,mul_zero]

theorem qA (hj : j ≤ min a d) (ha : 0 < a) (hd : 0 < d) (hk : 3 ≤ a+d+1) (hy : Function.Injective w) (ht : t ≤ n)
    {f : OddGrid.Mixed.PolyBox (a+1-j) (d-j) a d} (hf : f ∈ space w (localA (RingHom.id _) B j) t) :
    OddGrid.Mixed.LA B b w t f ∈ OddGrid.Mixed.Qtarget B b w t := by
  refine mem_space.mpr ⟨OddGrid.Mixed.lift_width true (by omega) f _,fun r => ?_⟩
  cases hr : ix a d r with
  | inl p => exact OddGrid.Mixed.p_to_q B b w r (OddGrid.Mixed.pA B b w hj ha hd hk hy ht hf r p hr)
  | inr q =>
    rw [mem_Q]
    intro i
    rw [OddGrid.Mixed.LA,OddGrid.Mixed.diff_eval B b w true (mem_space.mp hf).1,OddGrid.Mixed.diff_eval B b w true (mem_space.mp hf).1,
      labels,OddGrid.Mixed.nodes,hr]
    exact OddGrid.Mixed.backQ_B B b w hy hf i q

theorem qB (hj : j ≤ min a d) (ha : 0 < a) (hd : 0 < d) (hk : 3 ≤ a+d+1) (hy : Function.Injective w) (ht : t ≤ n)
    {f : OddGrid.Mixed.PolyBox (a-j) (d+1-j) a d} (hf : f ∈ space w (localB (RingHom.id _) B j) t) :
    OddGrid.Mixed.LB B b w t f ∈ OddGrid.Mixed.Qtarget B b w t := by
  refine mem_space.mpr ⟨OddGrid.Mixed.lift_width false (by omega) f _,fun r => ?_⟩
  cases hr : ix a d r with
  | inr q => exact OddGrid.Mixed.p_to_q B b w r (OddGrid.Mixed.pB B b w hj ha hd hk hy ht hf r q hr)
  | inl p =>
    rw [mem_Q]
    intro i
    rw [OddGrid.Mixed.LB,OddGrid.Mixed.diff_eval B b w false (mem_space.mp hf).1,OddGrid.Mixed.diff_eval B b w false (mem_space.mp hf).1,
      labels,OddGrid.Mixed.nodes,hr]
    exact OddGrid.Mixed.backQ_A B b w hy hf i p

section
variable {v : ℕ} (B : B1 a d (2*v+1)) (b : O v) (w : O v → K a d)
theorem sup_Q (hj : j ≤ min a d) (ha : 0 < a) (hd : 0 < d) (hk : 3 ≤ a+d+1) (hy : Function.Injective w) (ht : t ≤ 2*v+1) :
    imageA (RingHom.id _) B w j t ⊔ imageB (RingHom.id _) B w j t ≤ (OddGrid.Mixed.Qtarget B b w t).map (OddGrid.Mixed.read w j) := by
  apply sup_le
  · rintro _ ⟨f,rfl⟩
    exact ⟨_,OddGrid.Mixed.qA B b w hj ha hd hk hy ht f.property,OddGrid.Mixed.read_lift (l:=a+1) (m:=d) (j:=j) w (by omega) true (mem_space.mp f.property).1 _⟩
  · rintro _ ⟨f,rfl⟩
    exact ⟨_,OddGrid.Mixed.qB B b w hj ha hd hk hy ht f.property,OddGrid.Mixed.read_lift (l:=a) (m:=d+1) (j:=j) w (by omega) false (mem_space.mp f.property).1 _⟩

theorem inf_P (hj : j ≤ min a d) (ha : 0 < a) (hd : 0 < d) (hk : 3 ≤ a+d+1) (hy : Function.Injective w) (ht : t ≤ 2*v+1) :
    imageA (RingHom.id _) B w j t ⊓ imageB (RingHom.id _) B w j t ≤ (OddGrid.Mixed.Ptarget B b w t).map (OddGrid.Mixed.read w j) := by
  rintro _ ⟨⟨f,rfl⟩,⟨g,he⟩⟩
  have fa := OddGrid.Mixed.qA B b w hj ha hd hk hy ht f.property
  have gb := OddGrid.Mixed.qB B b w hj ha hd hk hy ht g.property
  have eq : OddGrid.Mixed.LA B b w t f.val = OddGrid.Mixed.LB B b w t g.val := by
    apply sub_eq_zero.mp
    apply OddGrid.Mixed.zero_front B b hk ((OddGrid.Mixed.Qtarget B b w t).sub_mem fa gb)
    intro i
    rw [Pi.sub_apply,sub_eq_zero]
    exact OddGrid.Mixed.equal_front hj hy ht (mem_space.mp f.property).1 (mem_space.mp g.property).1 he.symm i
  refine ⟨OddGrid.Mixed.LA B b w t f.val,?_,OddGrid.Mixed.read_lift (l:=a+1) (m:=d) (j:=j) w (by omega) true (mem_space.mp f.property).1 _⟩
  refine mem_space.mpr ⟨(mem_space.mp fa).1,fun r => ?_⟩
  cases hr : ix a d r with
  | inl p => exact OddGrid.Mixed.pA B b w hj ha hd hk hy ht f.property r p hr
  | inr q =>
    rw [eq]
    exact OddGrid.Mixed.pB B b w hj ha hd hk hy ht g.property r q hr

end
end
end Harborth.OddGrid.Mixed
end

/-! ### Final -/
section
namespace Harborth.OddGrid.Mixed
open Harborth.Common (A F)
open Harborth.EvenGrid.TraceSystem
open Finset Polynomial Harborth.Lists.Positive.Filtration Module
noncomputable section
variable {a d n t j : ℕ} (B : B1 a d n) (b : Fin n) (y : Fin n → K a d)

theorem pair_independent (a d : ℕ) :
    AlgebraicIndependent F (Sum.elim (nodes (a:=a) (d:=d)) labels) := by
  have h := (independent a d).comp (Sum.map (ix a d) (ix a d))
    ((Equiv.sumCongr (ix a d) (ix a d)).injective)
  convert h using 1
  funext i
  cases i <;> rfl

theorem outer_nodes (n : ℕ) (hk : 2 ≤ a+d+1) :
    ∃ y : Fin n → K a d, Function.Injective y ∧ ∀ i, y i ∈ ground labels := by
  let r : A (a+d+1) := ⟨0,by omega⟩
  let v := labels (a:=a) (d:=d) r
  have hv : Transcendental F v := (pair_independent a d).transcendental (.inr r)
  refine ⟨fun i => v^i.val,?_,fun i => (ground labels).toSubfield.pow_mem (label_mem _ r) _⟩
  intro i j h
  have eq : (X : F[X])^i.val = X^j.val := by
    apply (transcendental_iff_injective.mp hv)
    simpa using h
  apply Fin.ext
  simpa using congrArg natDegree eq

end
end Harborth.OddGrid.Mixed
end

/-! ### Chain -/
section
namespace Harborth.OddGrid.Slot
open Harborth.Straight Harborth.Formula Harborth.Detectors
open Module LinearMap
noncomputable section
variable {a b : ℕ}

theorem direct_rank (G : B1 a b 1) {V : Type} [AddCommMonoid V] [Module (K a b) V]
    (E : V →ₗ[K a b] Values G)
    (inj : Function.Injective E) (iso : ∀ x y, pairing G (E x) (E y) = 0) :
    finrank (K a b) V ≤ (crossings G).card := by
  have bound := finrank_isotropic_le (pairing G) (nondegenerate G) (LinearMap.range E) (by
    rintro _ ⟨f,rfl⟩ _ ⟨g,rfl⟩
    exact iso f g)
  rw [finrank_prod,finrank_pi,Fintype.card_coe,← (LinearEquiv.ofInjective E inj).finrank_eq] at bound
  omega

end
end Harborth.OddGrid.Slot
end
