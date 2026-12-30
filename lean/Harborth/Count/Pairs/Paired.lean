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
import Harborth.Count.Common.Path
import Harborth.Count.Odd.Extension
import Harborth.OneGrid.OddSpace.LiftFrac
import Harborth.Count.Pairs.Defs
import Harborth.Count.Common.Slot
import Harborth.Count.Even.Quotient
import Harborth.Count.Even.Samples
import Harborth.Count.Odd.Equal

/-!
# The count for an odd grid and an even third part: Paired
Paper: Section `sec:count`, Proposition `prop:redpairs`.
Parts: Pairs, Join, Count, Diagonal, Moves, Reduction, PairedSplit, PairedSystem, PairedScale,
PairedDegenerate, PairedMoments. Last result: `lower`.
-/

/-! ### Pairs -/
section
namespace Harborth.OddPairs
open Harborth.OddGrid Harborth.OddGrid.Mixed Module
noncomputable section
variable {a b n : ℕ}
abbrev PairIndex (a b j : ℕ) := SideA a b j ⊕ SideB a b j

def pairs (G : B1 a b n) (j : ℕ) (c : Fin n) :
    Submodule (K a b) (PairIndex a b j → K a b) where
  carrier := {f | (f ∘ Sum.inl) ∈ localA (RingHom.id _) G j c ∧
    (f ∘ Sum.inr) ∈ localB (RingHom.id _) G j c ∧
    traceA (K a b) a b j (f ∘ Sum.inl) = traceB (K a b) a b j (f ∘ Sum.inr)}
  zero_mem' := ⟨Submodule.zero_mem _,Submodule.zero_mem _,by simp⟩
  add_mem' := by
    rintro f g ⟨x,y,z⟩ ⟨u,v,w⟩
    refine ⟨Submodule.add_mem _ x u,Submodule.add_mem _ y v,?_⟩
    change traceA _ a b j (f ∘ Sum.inl + g ∘ Sum.inl) = traceB _ a b j (f ∘ Sum.inr + g ∘ Sum.inr)
    rw [map_add,map_add,z,w]
  smul_mem' := by
    rintro r f ⟨x,y,z⟩
    refine ⟨Submodule.smul_mem _ r x,Submodule.smul_mem _ r y,?_⟩
    change traceA _ a b j (r • (f ∘ Sum.inl)) = traceB _ a b j (r • (f ∘ Sum.inr))
    rw [map_smul,map_smul,z]

def s (G : B1 a b n) (j : ℕ) : ℤ := finrank (K a b) ↥(⨆ c, pairs G j c)

end
end Harborth.OddPairs
end

/-! ### Join -/
section
namespace Harborth.OddPairs
open Harborth.OddGrid Harborth.OddGrid.Mixed
open Harborth.EvenGrid.TraceSystem
open Harborth.EvenGrid (atNodes drop_ker graphs dualGraphs)
open Finset Module Harborth.Lists.Positive.Filtration
noncomputable section
variable {a d n t j : ℕ} (B : B1 a d n) (b : Fin n) (w : Fin n → K a d)

def frontA (j t : ℕ) := (atNodes w (traceA (K a d) a d j)).domRestrict
  (space w (localA (RingHom.id _) B j) t)
def frontB (j t : ℕ) := (atNodes w (traceB (K a d) a d j)).domRestrict
  (space w (localB (RingHom.id _) B j) t)

def imA (j t : ℕ) := LinearMap.range (frontA B w j t)
def imB (j t : ℕ) := LinearMap.range (frontB B w j t)

theorem sup_Q (hj : j ≤ min a d) (ha : 0 < a) (hd : 0 < d) (hk : 3 ≤ a+d+1) (hy : Function.Injective w) (ht : t ≤ n) :
    imA B w j t ⊔ imB B w j t ≤ (OddGrid.Mixed.Qtarget B b w t).map (OddGrid.Mixed.read w j) := by
  apply sup_le
  · rintro _ ⟨f,rfl⟩
    exact ⟨_,OddGrid.Mixed.qA B b w hj ha hd hk hy ht f.property,OddGrid.Mixed.read_lift (l:=a+1) (m:=d) (j:=j) w (by omega) true (mem_space.mp f.property).1 _⟩
  · rintro _ ⟨f,rfl⟩
    exact ⟨_,OddGrid.Mixed.qB B b w hj ha hd hk hy ht f.property,OddGrid.Mixed.read_lift (l:=a) (m:=d+1) (j:=j) w (by omega) false (mem_space.mp f.property).1 _⟩

theorem inf_P (hj : j ≤ min a d) (ha : 0 < a) (hd : 0 < d) (hk : 3 ≤ a+d+1) (hy : Function.Injective w) (ht : t ≤ n) :
    imA B w j t ⊓ imB B w j t ≤ (OddGrid.Mixed.Ptarget B b w t).map (OddGrid.Mixed.read w j) := by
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

abbrev total (j t : ℕ) :=
  D w (localA (RingHom.id _) B j) t + D w (localB (RingHom.id _) B j) t

theorem count_pairs (j t : ℕ) :
    total B w j t = finrank (K a d) ↥(imA B w j t ⊔ imB B w j t) + D w (pairs B j) t := by
  let k := (frontA B w j t).coprod (frontB B w j t)
  let u : LinearMap.ker k →ₗ[K a d] space w (pairs B j) t :=
    { toFun := fun f => ⟨Sum.elim f.val.1.val f.val.2.val,by
        obtain ⟨fa,ha⟩ := mem_space.mp f.val.1.property
        obtain ⟨fb,hb⟩ := mem_space.mp f.val.2.property
        refine mem_space.mpr ⟨mem_box.mpr ?_,fun c => ⟨ha c,hb c,?_⟩⟩
        · rintro (i|i)
          · exact mem_box.mp fa i
          exact mem_box.mp fb i
        have e := LinearMap.mem_ker.mp f.property
        unfold k at e
        rw [LinearMap.coprod_apply] at e
        funext r
        exact CharTwo.add_eq_zero.mp (congrFun (congrFun e c) r)⟩
      map_add' := by intros;apply Subtype.ext;funext i;cases i <;> rfl
      map_smul' := by intros;apply Subtype.ext;funext i;cases i <;> rfl }
  have inj : Function.Injective u := by
    intro f g e
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (funext fun i => congrFun (congrArg Subtype.val e) (.inl i)))
      (Subtype.ext (funext fun i => congrFun (congrArg Subtype.val e) (.inr i)))
  have surj : Function.Surjective u := by
    intro f
    obtain ⟨hf,he⟩ := mem_space.mp f.property
    refine ⟨⟨(⟨f.val ∘ Sum.inl,mem_space.mpr ⟨mem_box.mpr (fun i => mem_box.mp hf (.inl i)),
      fun c => (he c).1⟩⟩,⟨f.val ∘ Sum.inr,mem_space.mpr ⟨mem_box.mpr (fun i => mem_box.mp hf (.inr i)),
      fun c => (he c).2.1⟩⟩),LinearMap.mem_ker.mpr ?_⟩,?_⟩
    · unfold k
      rw [LinearMap.coprod_apply]
      funext c r
      exact CharTwo.add_eq_zero.mpr (congrFun (he c).2.2 r)
    apply Subtype.ext;funext i;cases i <;> rfl
  have h := k.finrank_range_add_finrank_ker
  rw [(LinearEquiv.ofBijective u ⟨inj,surj⟩).finrank_eq,finrank_prod] at h
  unfold k at h
  rw [LinearMap.range_coprod] at h
  unfold total imA imB D
  exact_mod_cast h.symm

end
end Harborth.OddPairs
end

/-! ### Count -/
section
namespace Harborth.OddPairs
open Harborth.OddGrid Harborth.OddGrid.Mixed
open Finset Polynomial Module Harborth.Lists.Positive.Filtration
open Harborth.Chains.Pencil (starC)
open Harborth.Common (F weight)
open Harborth.EvenGrid (constant_dim mix)
noncomputable section
variable {a h d : ℕ} {Z : Type} [Field Z] (φ : K a h →+* Z)
variable (u : Fin (2*d) → Z)
abbrev srcA := space u (fun _ => rowsA φ 0) d
abbrev srcB := space u (fun _ => rowsB φ 0) d

theorem sources (hu : Function.Injective u) :
    tau a h (2*d) ≤
      (finrank Z (srcA φ u):ℤ) + finrank Z (srcB φ u) := by
  rw [srcA,srcB,constant_dim hu (by omega),constant_dim hu (by omega)]
  have p := Nat.mul_le_mul_left d (rowsA_dim φ)
  have q := Nat.mul_le_mul_left d (rowsB_dim φ)
  zify at p q
  have half (x : ℕ) : (2*x+1)*(2*d)/2 = (2*x+1)*d := by
    rw [← mul_assoc,mul_right_comm];omega
  rw [tau,half,half]
  push_cast
  linarith only [p,q]

variable [CharP Z 2] (B : B1 a h (2*d)) (u : Fin (2*d) → Z)
variable (f : srcA φ u) (g : srcB φ u)

theorem form_zero (hu : Function.Injective u) (b : Fin (2*d)) :
    ∑ c, weight u c * ∑ p, ∑ q, ∑ r,
      term φ B c (ev (u c) f.val) p q r * value φ (ev (u c) g.val) p q r = 0 := by
  have hf := (mem_space.mp f.property).1
  have hg := (mem_space.mp g.property).1
  have hg' : g.val ∈ box Z _ (2*d-d) := by rw [show 2*d-d=d by omega];exact hg
  refine Eq.trans ?_ (rect_zero hu ((test B b (a+1) h a (h+1)).map φ) hf hg')
  refine sum_congr rfl fun c _ => ?_
  rw [← form_eval,hub_test B b c (a+1) h a (h+1) (by omega) (by omega)]

theorem sample_ortho (hu : Function.Injective u) (b : Fin (2*d)) :
    ∑ z : ↥(OddGrid.Mixed.marks B), Mixed.scale φ u z.val * OddGrid.Mixed.samples φ B u f.val z * OddGrid.Mixed.samples φ B u g.val z = 0 := by
  have eq := form_zero φ B u f g hu b
  let v (z : OddGrid.Mixed.Places a h (2*d)) := Mixed.scale φ u z *
    value φ (ev (u z.1) f.val) z.2.1 z.2.2.1 z.2.2.2 *
    value φ (ev (u z.1) g.val) z.2.1 z.2.2.1 z.2.2.2
  suffices H : ∑ z ∈ OddGrid.Mixed.marks B, v z = 0 by
    rw [← sum_attach] at H
    exact H
  rw [OddGrid.Mixed.marks,sum_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  refine Eq.trans ?_ eq
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
    sum_congr rfl fun r _ => ?_
  simp only [v,Mixed.scale,Mixed.term,mask]
  by_cases e : r = .inl p
  · subst r
    simp [vanA φ ((mem_space.mp f.property).2 c) p q]
  by_cases z : r = .inr q
  · subst r
    simp [vanB φ ((mem_space.mp g.property).2 c) p q]
  rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide)
      (B.bit (.inl (p,q)) (starC c r)) with k|k
  · simp [k]
  simp only [e,z,k,ne_eq,not_false_eq_true,true_and,if_true,map_one,mul_one]
  ring

def both (φ : K a h →+* Z) (B : B1 a h (2*d)) (u : Fin (2*d) → Z) (j i : ℕ) :=
  D u (localA φ B j) i + D u (localB φ B j) i

theorem initial (hu : Function.Injective u) (b : Fin (2*d)) :
    tau a h (2*d) ≤ mix B (ix a h) + both φ B u 0 d := by
  apply (sources φ u hu).trans
  have h := rank_pair (fun z : ↥(OddGrid.Mixed.marks B) => Mixed.scale φ u z.val) (fun z => OddGrid.Mixed.scale_ne φ u hu z.val)
    ((OddGrid.Mixed.samples φ B u).domRestrict (srcA φ u))
    ((OddGrid.Mixed.samples φ B u).domRestrict (srcB φ u))
    (fun f g => OddPairs.sample_ortho φ B u f g hu b)
  have e := (Nat.cast_le (α:=ℤ)).mpr h
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Fintype.card_coe,OddGrid.Mixed.marks_card] at e
  exact e.trans (add_le_add le_rfl (add_le_add
    (OddGrid.Mixed.kernels φ B u (rowsA φ 0) d).le (OddGrid.Mixed.kernels φ B u (rowsB φ 0) d).le))

end
end Harborth.OddPairs
end

/-! ### Diagonal -/
section
namespace Harborth.OddPairs
open Harborth.OddGrid Harborth.OddGrid.Mixed
open Harborth.EvenGrid.TraceSystem
open Harborth.EvenGrid (atNodes drop_ker graphs dualGraphs)
open Finset Module Harborth.Lists.Positive.Filtration
noncomputable section
variable {a h n i t j : ℕ} (B : B1 a h n) (b : Fin n) (u : Fin n → K a h)
set_option maxHeartbeats 1000000
theorem rest (hu : Function.Injective u) (hi : i ≤ n) :
    total B u j i ≤
      (finrank (K a h) ↥(imA B u j i ⊔ imB B u j i):ℤ) +
      finrank (K a h) ↥(imA B u j i ⊓ imB B u j i) +
      (total B u (j+1) i) := by
  have ia : Function.Injective (shift (K a h) (a+1) h (a+h+1) j) := shift_inj (RingHom.id (K a h)) (by omega) (by omega)
  have ib : Function.Injective (shift (K a h) a (h+1) (a+h+1) j) := shift_inj (RingHom.id (K a h)) (by omega) (by omega)
  have a₁ := drop_ker hu hi (localA (RingHom.id _) B j) (localA (RingHom.id _) B (j+1))
    _ (traceA (K a h) a h j) ia (division (by omega) ia) (fun _ _ z => shift_localA (RingHom.id _) z)
  have b₁ := drop_ker hu hi (localB (RingHom.id _) B j) (localB (RingHom.id _) B (j+1))
    _ (traceB (K a h) a h j) ib (division (by omega) ib) (fun _ _ z => shift_localB (RingHom.id _) z)
  have a₂ := ((atNodes u (traceA (K a h) a h j)).domRestrict (space u (localA (RingHom.id _) B j) i)).finrank_range_add_finrank_ker
  have b₂ := ((atNodes u (traceB (K a h) a h j)).domRestrict (space u (localB (RingHom.id _) B j) i)).finrank_range_add_finrank_ker
  have e := Submodule.finrank_sup_add_finrank_inf_eq (imA B u j i) (imB B u j i)
  unfold imA imB frontA frontB at e ⊢
  unfold total
  unfold D at a₁ b₁ ⊢
  zify at a₂ b₂ e
  linarith! only [a₂,b₂,e,a₁,b₁]

def first (t : ℕ) := D u (dualGraphs ((cut B).cells.block Mixed.labels b)) t
def second (t : ℕ) := D u (graphs ((cut B).cells.block Mixed.labels b)) t

end
end Harborth.OddPairs
end

/-! ### Moves -/
section
namespace Harborth.OddPairs
open Harborth.OddGrid Harborth.OddGrid.Mixed
open Harborth.EvenGrid.TraceSystem
open Finset Module Harborth.Lists.Positive.Filtration
noncomputable section
variable {a h n i t j : ℕ} (B : B1 a h n) (b : Fin n) (u : Fin n → K a h)
set_option maxHeartbeats 1000000

theorem total_zero (hj : min a h < j) (t : ℕ) : total B u j t = 0 := by
  have ha : IsEmpty (SideA a h j) := ⟨fun x => by
    have hx := x.1.isLt
    have hy := x.2.1.isLt
    omega⟩
  have hb : IsEmpty (SideB a h j) := ⟨fun x => by
    have hx := x.1.isLt
    have hy := x.2.1.isLt
    omega⟩
  simp only [total,D,finrank_zero_of_subsingleton,Nat.cast_zero,zero_add]

theorem end_pairs (hu : Function.Injective u) (ht : t ≤ n) (hj : j = min a h) :
    D u (pairs B j) t ≤ 0 := by
  have e : imA B u j t ⊓ imB B u j t = ⊥ := by
    rcases le_total a h with l|l
    · have emp : IsEmpty (SideB a h j) := ⟨fun x => by
        have := x.1.isLt
        omega⟩
      have z : imB B u j t = ⊥ := LinearMap.range_eq_bot.mpr
        (LinearMap.ext fun x => by rw [Subsingleton.elim x 0,map_zero];rfl)
      rw [z,inf_bot_eq]
    have emp : IsEmpty (SideA a h j) := ⟨fun x => by
      have := x.2.1.isLt
      omega⟩
    have z : imA B u j t = ⊥ := LinearMap.range_eq_bot.mpr
      (LinearMap.ext fun x => by rw [Subsingleton.elim x 0,map_zero];rfl)
    rw [z,bot_inf_eq]
  have r := rest (j:=j) B u hu ht
  rw [count_pairs,e,finrank_bot,Nat.cast_zero,total_zero B u (by omega)] at r
  omega

def fee (j : ℕ) := if j < min a h then s B j else 0

variable {d : ℕ} (B : B1 a h (2*d)) (b : Fin (2*d)) (u : Fin (2*d) → K a h)

end
end Harborth.OddPairs
end

/-! ### Reduction -/
section
namespace Harborth.OddPairs
open Harborth.OddGrid Harborth.OddGrid.Mixed
open Harborth.EvenGrid.TraceSystem
open Finset Module Harborth.Lists.Positive.Filtration
open Harborth.Straight Harborth.Formula
open Harborth.Common (F)
noncomputable section
variable {a h d n : ℕ}
set_option maxHeartbeats 1200000

theorem cost_hub (B : B1 a h n) (v : Fin n) : cost (hub v B) 0 = cost B v := by
  have e : test (hub v B) 0 = test B v := by funext l m L M;exact test_hub v B l m L M
  have A (j : ℕ) : SA (hub v B) 0 j = SA B v j := by rw [SA,e,SA]
  have C (j : ℕ) : SB (hub v B) 0 j = SB B v j := by rw [SB,e,SB]
  have a' (j : ℕ) : sigmaA (hub v B) 0 j = sigmaA B v j := by unfold sigmaA; rw [A]
  have b' (j : ℕ) : sigmaB (hub v B) 0 j = sigmaB B v j := by unfold sigmaB; rw [C]
  simp only [cost,a',b']

end
end Harborth.OddPairs
end

/-! ### PairedSplit -/
section
namespace Harborth.OddPairs.Paired
open Harborth.OddGrid Harborth.OddGrid.Mixed Module Finset Matrix LinearMap
noncomputable section
variable {a b n j l m L N : ℕ}
set_option maxHeartbeats 1200000

abbrev Core (a b j : ℕ) := Box (a-j) (b-j) (a+b+1)
abbrev Both (I : Type) := I ⊕ I
abbrev idK (a b : ℕ) := RingHom.id (K a b)
def push {I J : Type} [Fintype I] [DecidableEq J] (r : I → J)
    (f : I → K a b) : J → K a b := ∑ i, Pi.single (r i) (f i)
def ax (e : Fin 2) (i : Core a b j) : SideA a b j :=
  (⟨i.1.val+e.val,by omega⟩,i.2)
def by' (e : Fin 2) (i : Core a b j) : SideB a b j :=
  (i.1,⟨i.2.1.val+e.val,by omega⟩,i.2.2)
def join (a b j : ℕ) :
    (Both (Core a b j) → K a b) →ₗ[K a b] (PairIndex a b j → K a b) where
  toFun f := Sum.elim
    (push (ax 0) (f ∘ Sum.inl) + push (ax 1) (f ∘ Sum.inr))
    (push (by' 0) (f ∘ Sum.inl) + push (by' 1) (f ∘ Sum.inr))
  map_add' := by
    intros; funext i; cases i <;> simp [push,Pi.single_add,sum_add_distrib] <;> abel
  map_smul' := by
    intros; funext i; cases i <;> simp [push,Finset.sum_apply,Pi.single_apply,mul_sum,mul_add,mul_ite]

lemma eval_join (f : Both (Core a b j) → K a b) (p q r) :
    value (idK a b) (join a b j f ∘ Sum.inl) p q r =
      value (idK a b) (f ∘ Sum.inl) p q r + x p * value (idK a b) (f ∘ Sum.inr) p q r ∧
    value (idK a b) (join a b j f ∘ Sum.inr) p q r =
      value (idK a b) (f ∘ Sum.inl) p q r + y q * value (idK a b) (f ∘ Sum.inr) p q r := by
  constructor <;>
    simp only [join,push,value,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply,Sum.elim_inl,
      Sum.elim_inr,Pi.add_apply,Finset.sum_apply,add_mul,sum_add_distrib,sum_mul] <;>
    congr 1 <;> rw [sum_comm] <;>
    simp [Pi.single_apply,ite_mul,ax,by',pow_succ,mul_sum] <;>
    apply sum_congr rfl <;> intros <;> ring

def diff (a b j : ℕ) : (PairIndex a b j → K a b) →ₗ[K a b] (Trace (a+b+1) j → K a b) where
  toFun f := traceA _ a b j (f ∘ Sum.inl) - traceB _ a b j (f ∘ Sum.inr)
  map_add' f g := by
    change traceA _ a b j (f ∘ Sum.inl + g ∘ Sum.inl) -
      traceB _ a b j (f ∘ Sum.inr + g ∘ Sum.inr) = _
    rw [map_add,map_add]; abel
  map_smul' c f := by
    change traceA _ a b j (c • (f ∘ Sum.inl)) - traceB _ a b j (c • (f ∘ Sum.inr)) = _
    rw [map_smul,map_smul,smul_sub,RingHom.id_apply]

lemma presentation (hj : j < min a b) : LinearMap.range (join a b j) = ker (diff a b j) := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨f,rfl⟩
    apply mem_ker.mpr
    apply sub_eq_zero.mpr
    have e (s : Fin 2) (i : Core a b j) :
        collapse (show a+1+b=a+b+1 by omega) (ax s i) =
        collapse (show a+(b+1)=a+b+1 by omega) (by' s i) := by
      refine Prod.ext ?_ rfl
      apply Fin.ext
      simp only [collapse,ax,by']; omega
    change traceA _ a b j (push (ax 0) (f ∘ Sum.inl) + push (ax 1) (f ∘ Sum.inr)) =
      traceB _ a b j (push (by' 0) (f ∘ Sum.inl) + push (by' 1) (f ∘ Sum.inr))
    simp only [traceA,traceB,push,map_add,map_sum,trace_single,e]
  have hi : Function.Injective (join a b j) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    have van (p q r) := eval_join f p q r
    simp only [hf,show (0 : PairIndex a b j → K a b) ∘ Sum.inl = (0 : SideA a b j → K a b) from rfl,
      show (0 : PairIndex a b j → K a b) ∘ Sum.inr = (0 : SideB a b j → K a b) from rfl] at van
    have z {u v} (p q r) : value (idK a b) (0 : Coef u v a b (K a b)) p q r = 0 := by simp [value]
    simp only [z] at van
    have d : f ∘ Sum.inr = 0 := by
      apply values_inj (idK a b) (by omega) (by omega)
      intro p q r
      apply (mul_eq_zero.mp _).resolve_left (sep_nodes (idK a b) p q)
      rw [idK,RingHom.id_apply,RingHom.id_apply,add_mul,add_left_cancel ((van p q r).1.symm.trans (van p q r).2),CharTwo.add_self_eq_zero]
    have h : f ∘ Sum.inl = 0 := by
      apply values_inj (idK a b) (by omega) (by omega)
      intro p q r
      simpa only [d,z,mul_zero,add_zero] using (van p q r).1.symm
    funext i
    cases i with
    | inl i => exact congrFun h i
    | inr i => exact congrFun d i
  have sur : Function.Surjective (diff a b j) := by
    intro f
    obtain ⟨u,hu⟩ := trace_surj (Z:=K a b) (show a+1+b=a+b+1 by omega) (j:=j) (by omega) f
    refine ⟨Sum.elim u 0,?_⟩
    change traceMap _ j _ u - traceB _ a b j 0 = _
    rw [map_zero,sub_zero,hu]
  have e := (diff a b j).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr sur,finrank_top,finrank_pi,finrank_pi] at e
  rw [finrank_range_of_inj hi,finrank_pi]
  have eq : Fintype.card (PairIndex a b j) =
      Fintype.card (Trace (a+b+1) j) + Fintype.card (Both (Core a b j)) := by
    simp only [PairIndex,SideA,SideB,Box,Trace,Both,Core,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum]
    rw [show a+1-j=a-j+1 by omega,show b+1-j=b-j+1 by omega,
      show a+b+1-1-2*j=a-j+(b-j) by omega];ring
  exact le_of_eq (Nat.add_left_cancel (e.trans eq))

end
end Harborth.OddPairs.Paired
end

/-! ### PairedSystem -/
section
namespace Harborth.OddPairs.Paired
open Harborth.OddGrid Harborth.OddGrid.Mixed Module Finset Matrix LinearMap
noncomputable section
variable {a b n j l m L N : ℕ}
set_option maxHeartbeats 1200000

open Harborth.OddGrid.Slot.Lim (y_ne x_ne)

def mix (a b l m : ℕ) (t : K a b) :=
  fromBlocks (zeroA a b l m)
    (Matrix.of fun r i => t * x r.1 * zeroA a b l m r i)
    (Matrix.of fun r i => t * (y r.1)⁻¹ * zeroB a b l m r i)
    (zeroB a b l m)

def dual (a b L N : ℕ) (t : K a b) :=
  fromBlocks (zeroB a b L N)ᵀ
    (Matrix.of fun i r => t * x r.1 * zeroA a b L N r i)
    (Matrix.of fun i r => t * (y r.1)⁻¹ * zeroB a b L N r i)
    (zeroA a b L N)ᵀ

def moments (G : B1 a b n) (v : Fin n) (l m L N : ℕ) :=
  fromBlocks (test G v l m L N) 0 0 (test G v l m L N)
def sys (G : B1 a b n) (v : Fin n) (j : ℕ) (t : K a b) :=
  coeffs (mix a b (a-j) (b-j) t)
    (moments G v (a-j) (b-j) (a+(j+1)) (b+(j+1)))
    (dual a b (a+(j+1)) (b+(j+1)) t)

lemma limit (G : B1 a b n) (v : Fin n) (j : ℕ) :
    finrank (K a b) (sys G v j 0) ≤ sigmaA G v (j+1) + sigmaB G v (j+1) := by
  let A := coeffs (zeroA a b (a-j) (b-j)) (test G v (a-j) (b-j) (a+(j+1)) (b+(j+1)))
    (zeroB a b (a+(j+1)) (b+(j+1)))ᵀ
  let B := coeffs (zeroB a b (a-j) (b-j)) (test G v (a-j) (b-j) (a+(j+1)) (b+(j+1)))
    (zeroA a b (a+(j+1)) (b+(j+1)))ᵀ
  have mem (f : sys G v j 0) : f.val ∘ Sum.inl ∈ A ∧ f.val ∘ Sum.inr ∈ B := by
    obtain ⟨h,u,hu⟩ := f.property
    have h := mem_ker.mp h
    refine ⟨⟨mem_ker.mpr ?_, u ∘ Sum.inl, ?_⟩, ⟨mem_ker.mpr ?_, u ∘ Sum.inr, ?_⟩⟩
    · funext i
      simpa [mix,mulVecLin_apply,fromBlocks_mulVec,mulVec,dotProduct] using congrFun h (.inl i)
    · funext i
      simpa [moments,dual,mulVecLin_apply,fromBlocks_mulVec,mulVec,dotProduct,vecMul,mul_comm] using congrFun hu (.inl i)
    · funext i
      simpa [mix,mulVecLin_apply,fromBlocks_mulVec,mulVec,dotProduct] using congrFun h (.inr i)
    · funext i
      simpa [moments,dual,mulVecLin_apply,fromBlocks_mulVec,mulVec,dotProduct,vecMul,mul_comm] using congrFun hu (.inr i)
  let F : sys G v j 0 →ₗ[K a b] A × B :=
    { toFun := fun f => (⟨f.val ∘ Sum.inl,(mem f).1⟩,⟨f.val ∘ Sum.inr,(mem f).2⟩)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective F := by
    intro f g h
    apply Subtype.ext
    funext i
    cases i with
    | inl i => exact congrFun (congrArg (fun z : A × B => z.1.val) h) i
    | inr i => exact congrFun (congrArg (fun z : A × B => z.2.val) h) i
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod] at bound
  unfold sigmaA sigmaB SA SB
  rw [show a+1-(j+1)=a-j by omega,show b+1-(j+1)=b-j by omega]
  exact bound

end
end Harborth.OddPairs.Paired
end

/-! ### PairedScale -/
section
namespace Harborth.OddPairs.Paired
open Harborth.OddGrid Harborth.OddGrid.Mixed Module Finset Matrix LinearMap
noncomputable section
variable {a b n j l m L N : ℕ}
set_option maxHeartbeats 1200000

open Harborth.OddGrid.Slot.Lim
open Harborth.Common (weight F)
open Harborth.Chains.Pencil (starC)
open Harborth.Common.Limits Harborth.Lists.OrderOne.Shift

abbrev t (a b : ℕ) := eps (K a b)
def specialize (a b : ℕ) : Slot.Lim.Ring a b →+* Ext a b :=
  (MvPolynomial.aeval (R:=F) (Sum.elim (Sum.elim
    (fun p => t a b * emb a b (x p)) (fun q => (t a b)⁻¹ * emb a b (y q)))
    (fun r => emb a b (lam r)))).toRingHom

abbrev Rel (u : K a b) (v : Ext a b) := Good (incR a b) (OddPairs.Paired.specialize a b) u v
lemma rx (p : O a) : Rel (x p) (t a b * emb a b (x p)) := by
  have h := Good.image (incR a b) (OddPairs.Paired.specialize a b) (MvPolynomial.X (.inl (.inl p)))
  unfold OddPairs.Paired.specialize at *
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X] at h
  exact h
lemma ry (q : O b) : Rel (y q) ((t a b)⁻¹ * emb a b (y q)) := by
  have h := Good.image (incR a b) (OddPairs.Paired.specialize a b) (MvPolynomial.X (.inl (.inr q)))
  unfold OddPairs.Paired.specialize at *
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X] at h
  exact h
lemma rl (r : T a b) : Rel (lam r) (emb a b (lam r)) := by
  have h := Good.image (incR a b) (OddPairs.Paired.specialize a b) (MvPolynomial.X (.inr r))
  unfold OddPairs.Paired.specialize at *
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X] at h
  exact h
lemma ryi (q : O b) : Rel (y q)⁻¹ (t a b * emb a b (y q)⁻¹) := by
  have h := (ry (a:=a) q).inv (incR_inj a b) (mul_ne_zero (inv_ne_zero (tau_ne _))
    ((map_ne_zero_iff _ (emb a b).injective).mpr (y_ne _)))
  rw [mul_inv,inv_inv] at h
  rw [map_inv₀]; exact h

lemma rwgt {I : Type} [Fintype I] [DecidableEq I] {z : I → K a b}
    (hz : Function.Injective z) {s : Ext a b} (hs : s ≠ 0)
    (h : ∀ i, Rel (z i) (s * emb a b (z i))) (i : I) :
    Rel (weight z i) ((s⁻¹)^(Fintype.card I - 1) * emb a b (weight z i)) := by
  have w := Good.weight (incR_inj a b) h
    (fun i j e => hz ((emb a b).injective (mul_left_cancel₀ hs e))) i
  simpa [weight,← mul_add,mul_inv,prod_mul_distrib,mul_comm] using w

def deg (a b : ℕ) {k : ℕ} (i : Box l m k) :=
  t a b ^ i.1.val * (t a b)⁻¹ ^ i.2.1.val
def wt (a b : ℕ) := (t a b)⁻¹ ^ (2*a) * t a b ^ (2*b)
lemma rtest (G : B1 a b n) (v : Fin n) (i : Box L N (a+b+1)) (u : Box l m (a+b+1)) :
    Rel (test G v l m L N i u) (wt a b * deg a b i * deg a b u * emb a b (test G v l m L N i u)) := by
  have wx := rwgt xin (tau_ne _) (rx (a:=a) (b:=b))
  have wy := rwgt yin (inv_ne_zero (tau_ne _)) (ry (a:=a) (b:=b))
  simp only [O,Fintype.card_fin,Nat.add_sub_cancel,inv_inv] at wx wy
  have wl (r : T a b) : Rel (weight lam r) (emb a b (weight lam r)) := by
    have h := Good.weight (incR_inj a b) rl ((emb a b).injective.comp lin) r
    simpa [weight] using h
  simp only [test,of_apply,map_sum,mul_sum]
  refine Good.sum _ fun p => Good.sum _ fun q => Good.sum _ fun r => ?_
  have h : Rel (mask G v p q r) (emb a b (mask G v p q r)) := by
    unfold mask
    rcases (show ∀ x : F, x = 0 ∨ x = 1 by decide) (G.bit (.inl (p,q)) (starC v r)) with e|e
    · rw [e,map_zero,map_zero]; exact Good.zero
    rw [e,map_one,map_one]; exact Good.one
  convert ((((((wx p).mul (wy q)).mul (wl r)).mul h).mul
    ((rx p).pow (u.1.val+i.1.val))).mul ((ry q).pow (u.2.1.val+i.2.1.val))).mul
      ((rl r).pow (u.2.2.val+i.2.2.val)) using 1
  simp only [wt,deg,map_mul,map_pow,pow_add,mul_pow]; ring

def fa (a b : ℕ) (r : O a × Fin m) := (t a b) ^ r.2.val
def fb (a b : ℕ) (r : O b × Fin l) := (t a b)⁻¹ ^ r.2.val

lemma ra (r : O a × Fin m) (i : Box l m (a+b+1)) :
    Rel (zeroA a b l m r i) (fa a b r * deg a b i * emb a b (zeroA a b l m r i)) := by
  simp only [zeroA,of_apply]
  split
  next h =>
    convert ((rx r.1).pow i.1.val).mul ((rl (.inl r.1)).pow i.2.2.val) using 1
    simp only [fa,h,deg,mul_pow,map_mul,map_pow]
    have e := pow_ne_zero i.2.1.val (tau_ne (K a b))
    rw [inv_pow];field_simp [e]
  simp only [map_zero,mul_zero];exact Good.zero

lemma rb (r : O b × Fin l) (i : Box l m (a+b+1)) :
    Rel (zeroB a b l m r i) (fb a b r * deg a b i * emb a b (zeroB a b l m r i)) := by
  simp only [zeroB,of_apply]
  split
  next h =>
    convert ((ry r.1).pow i.2.1.val).mul ((rl (.inr r.1)).pow i.2.2.val) using 1
    simp only [fb,h,deg,mul_pow,map_mul,map_pow]
    have e := pow_ne_zero i.1.val (tau_ne (K a b))
    rw [inv_pow];field_simp [e]
  simp only [map_zero,mul_zero];exact Good.zero

end
end Harborth.OddPairs.Paired
end

/-! ### PairedDegenerate -/
section
namespace Harborth.OddPairs.Paired
open Harborth.OddGrid Harborth.OddGrid.Mixed Module Finset Matrix LinearMap
noncomputable section
variable {a b n j l m L N : ℕ}
set_option maxHeartbeats 1200000

open Harborth.OddGrid.Slot.Lim
open Harborth.Common (weight F)
open Harborth.Common.Limits Harborth.Lists.OrderOne.Shift

section
variable {I J : Type} [Fintype I] [Fintype J]

def pencil (u v : K a b) := emb a b v + t a b * (emb a b u - emb a b v)

lemma transfer {A B : Matrix I J (K a b)}
    (r : I → Ext a b) (c : J → Ext a b) (hr : ∀ i, r i ≠ 0) (hc : ∀ j, c j ≠ 0)
    (h : ∀ i j, Rel (A i j) (r i * c j * pencil (A i j) (B i j))) :
    finrank (K a b) (ker A.mulVecLin) ≤ finrank (K a b) (ker B.mulVecLin) := by
  let P := Matrix.of fun i j => pencil (A i j) (B i j)
  let Q := Matrix.of fun i j => r i * c j * P i j
  have first : finrank (K a b) (ker A.mulVecLin) ≤ finrank (Ext a b) (ker Q.mulVecLin) :=
    Good.nullity (incR_inj a b) (ψ:=OddPairs.Paired.specialize a b) h
  have last : finrank (Ext a b) (ker P.mulVecLin) ≤ finrank (K a b) (ker B.mulVecLin) := by
    apply Good.nullity (φ:=inc) (ψ:=Polynomial.evalRingHom 0) inc_inj
    intro i j
    change Red (pencil (A i j) (B i j)) (B i j)
    have e := (Red.const (B i j)).add (eps_red.mul (Red.const (A i j - B i j)))
    simpa [pencil,t,emb] using e
  refine first.trans (le_trans ?_ last)
  have mem (f : ker Q.mulVecLin) : (fun j => c j * f.val j) ∈ ker P.mulVecLin := by
    apply mem_ker.mpr
    funext i
    apply (mul_eq_zero.mp _).resolve_left (hr i)
    rw [← Pi.zero_apply (M:=fun _ : I => Ext a b) i,← mem_ker.mp f.property]
    simp only [Q,mulVecLin_apply,mulVec,dotProduct,of_apply,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  let u : ker Q.mulVecLin →ₗ[Ext a b] ker P.mulVecLin :=
    { toFun := fun f => ⟨_,mem f⟩
      map_add' := by intros; apply Subtype.ext; funext; simp [mul_add]
      map_smul' := by intros; apply Subtype.ext; funext; simp [mul_left_comm] }
  apply LinearMap.finrank_le_finrank_of_injective (f:=u)
  intro f g e
  apply Subtype.ext
  funext j
  exact mul_left_cancel₀ (hc j) (congrFun (congrArg Subtype.val e) j)
end

lemma pself (u : K a b) : pencil u u = emb a b u := by simp [pencil]
lemma pzero (u : K a b) : pencil u 0 = t a b * emb a b u := by simp [pencil]
lemma relzero (s : Ext a b) : Rel 0 (s * pencil 0 0) := by
  rw [pself,map_zero,mul_zero]; exact Good.zero

def row (a b l m L N : ℕ) :=
  Sum.elim (Sum.elim
    (fun i : Box L N (a+b+1) => wt a b * deg a b i)
    (fun i : Box L N (a+b+1) => wt a b * deg a b i))
    (Sum.elim (fa a b (m:=m)) (fb a b (l:=l)))

def col (a b l m L N : ℕ) :=
  Sum.elim (Sum.elim
    (fun i : Box l m (a+b+1) => deg a b i)
    (fun i : Box l m (a+b+1) => deg a b i))
    (Sum.elim (fun r : O b × Fin L => (wt a b)⁻¹ * fb a b r)
      (fun r : O a × Fin N => (wt a b)⁻¹ * fa a b r))

lemma wt_ne (a b : ℕ) : wt a b ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (inv_ne_zero (tau_ne _))) (pow_ne_zero _ (tau_ne _))

lemma cancellation (d f z : Ext a b) :
    wt a b * d * ((wt a b)⁻¹ * f) * z = f * d * z := by
  field_simp [wt_ne]

def full (G : B1 a b n) (v : Fin n) (l m L N : ℕ) (s : K a b) :=
  fromBlocks (moments G v l m L N) (dual a b L N s) (mix a b l m s) 0

lemma ax_cross (r : O a × Fin m) (i : Box l m (a+b+1)) :
    Rel (x r.1 * zeroA a b l m r i)
      (fa a b r * deg a b i * pencil (x r.1 * zeroA a b l m r i) 0) := by
  rw [pzero,map_mul]
  convert (rx r.1).mul (ra r i) using 1;ring

lemma by_cross (r : O b × Fin l) (i : Box l m (a+b+1)) :
    Rel ((y r.1)⁻¹ * zeroB a b l m r i)
      (fb a b r * deg a b i * pencil ((y r.1)⁻¹ * zeroB a b l m r i) 0) := by
  rw [pzero,map_mul]
  convert (ryi r.1).mul (rb r i) using 1;ring

lemma specialize_full (G : B1 a b n) (v : Fin n) (l m L N : ℕ) :
    finrank (K a b) (ker (full G v l m L N 1).mulVecLin) ≤
      finrank (K a b) (ker (full G v l m L N 0).mulVecLin) := by
  apply transfer (row a b l m L N) (col a b l m L N)
  · rintro ((i|i)|(r|r)) <;> simp [row,deg,fa,fb,wt_ne,t,tau_ne]
  · rintro ((i|i)|(r|r)) <;> simp [col,deg,fa,fb,wt_ne,t,tau_ne]
  rintro ((i|i)|(r|r)) ((u|u)|(z|z)) <;>
    simp only [full,moments,dual,mix,row,col,Sum.elim_inl,Sum.elim_inr,
      fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
      transpose_apply,of_apply,Matrix.zero_apply,one_mul,zero_mul,cancellation]
  all_goals first
    | exact relzero _
    | exact ax_cross _ _
    | exact by_cross _ _
    | rw [pself];exact rtest G v _ _
    | rw [pself];exact ra _ _
    | rw [pself];exact rb _ _

end
end Harborth.OddPairs.Paired
end

/-! ### PairedMoments -/
section
namespace Harborth.OddPairs.Paired
open Harborth.OddGrid Harborth.OddGrid.Mixed Module Finset Matrix LinearMap
noncomputable section
variable {a b n j l m L N : ℕ}
set_option maxHeartbeats 1200000

open Harborth.OddGrid.Slot.Lim (y_ne)
open Harborth.EvenGrid (recover)

variable (G : B1 a b n) (v c : Fin n)
lemma endpoint (hl : l+L ≤ 2*a+1) (hm : m+N ≤ 2*b+1)
    {f : Coef l m a b (K a b)} (hf : f ∈ supported (idK a b) G c l m)
    (i : Box L N (a+b+1)) :
    (test G v l m L N).mulVecLin f i =
      (∑ p, ∑ q, Mixed.term (idK a b) G c f p q (.inl p) * x p ^ i.1.val *
        y q ^ i.2.1.val * lam (.inl p) ^ i.2.2.val) +
      (∑ q, ∑ p, Mixed.term (idK a b) G c f p q (.inr q) * x p ^ i.1.val *
        y q ^ i.2.1.val * lam (.inr q) ^ i.2.2.val) := by
  rw [hub_test G c v l m L N hl hm]
  change ((test G c l m L N).map (idK a b)).mulVecLin f i = _
  rw [eval_moments]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [sum_eq_single p]
    · rfl
    · intro r _ e; rw [off _ _ _ hf _ _ _ (by simpa) (by simp)];simp
    · simp
  · rw [sum_eq_single q]
    · rfl
    · intro r _ e; rw [off _ _ _ hf _ _ _ (by simp) (by simpa)];simp
    · simp

lemma include_pair (hj : j < min a b) {f : Both (Core a b j) → K a b}
    (hf : join a b j f ∈ pairs G j c) : f ∈ sys G v j 1 := by
  let H := f ∘ Sum.inl
  let D := f ∘ Sum.inr
  have hp (p q) : OddGrid.Mixed.value (idK a b) H p q (.inl p) = x p * OddGrid.Mixed.value (idK a b) D p q (.inl p) :=
    CharTwo.add_eq_zero.mp (((eval_join f p q (.inl p)).1).symm.trans (vanA _ hf.1.2 p q))
  have hq (p q) : OddGrid.Mixed.value (idK a b) D p q (.inr q) = (y q)⁻¹ * OddGrid.Mixed.value (idK a b) H p q (.inr q) := by
    have h : OddGrid.Mixed.value (idK a b) H p q (.inr q) = y q * OddGrid.Mixed.value (idK a b) D p q (.inr q) :=
      CharTwo.add_eq_zero.mp (((eval_join f p q (.inr q)).2).symm.trans (OddGrid.Mixed.vanB _ hf.2.1.2 p q))
    rw [h,inv_mul_cancel_left₀ (y_ne q)]
  have supp : H ∈ supported (idK a b) G c (a-j) (b-j) ∧
      D ∈ supported (idK a b) G c (a-j) (b-j) := by
    have hz (p q r) (e : r ≠ .inl p) (d : r ≠ .inr q)
        (z : G.bit (.inl (p,q)) (Harborth.Chains.Pencil.starC c r) = 1) :
        OddGrid.Mixed.value (idK a b) H p q r = 0 ∧ OddGrid.Mixed.value (idK a b) D p q r = 0 := by
      have h : OddGrid.Mixed.value (idK a b) H p q r = x p * OddGrid.Mixed.value (idK a b) D p q r :=
        CharTwo.add_eq_zero.mp (((eval_join f p q r).1).symm.trans (hf.1.1 p q r e d z))
      have k : OddGrid.Mixed.value (idK a b) H p q r = y q * OddGrid.Mixed.value (idK a b) D p q r :=
        CharTwo.add_eq_zero.mp (((eval_join f p q r).2).symm.trans (hf.2.1.1 p q r e d z))
      have t : OddGrid.Mixed.value (idK a b) D p q r = 0 := by
        apply (mul_eq_zero.mp _).resolve_left (sep_nodes (idK a b) p q)
        rw [idK,RingHom.id_apply,RingHom.id_apply,add_mul,← h,← k,CharTwo.add_self_eq_zero]
      exact ⟨by rw [h,t,mul_zero],t⟩
    exact ⟨fun p q r e d z => (hz p q r e d z).1,fun p q r e d z => (hz p q r e d z).2⟩
  constructor
  · apply mem_ker.mpr
    funext r
    cases r with
    | inl r =>
      refine congrFun (g:=0) (f:=fun i => (mix a b (a-j) (b-j) 1).mulVecLin f (.inl (r.1,i))) ?_ r.2
      apply recover (yin (a:=a)) (by simp [O]; omega)
      intro q
      have e : OddGrid.Mixed.value (idK a b) H r.1 q (.inl r.1) +
          x r.1 * OddGrid.Mixed.value (idK a b) D r.1 q (.inl r.1) = 0 := CharTwo.add_eq_zero.mpr (hp _ _)
      rw [← e]
      simp only [mix,mulVecLin_apply,mulVec,dotProduct,zeroA,of_apply,sum_mul]
      rw [sum_comm]
      simp [OddGrid.Mixed.value,H,D,ite_mul,mul_ite,mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intros <;> ring
    | inr r =>
      refine congrFun (g:=0) (f:=fun i => (mix a b (a-j) (b-j) 1).mulVecLin f (.inr (r.1,i))) ?_ r.2
      apply recover (xin (h:=b)) (by simp [O]; omega)
      intro p
      have e : (y r.1)⁻¹ * OddGrid.Mixed.value (idK a b) H p r.1 (.inr r.1) +
          OddGrid.Mixed.value (idK a b) D p r.1 (.inr r.1) = 0 := CharTwo.add_eq_zero.mpr (hq _ _).symm
      rw [← e]
      simp only [mix,mulVecLin_apply,mulVec,dotProduct,zeroB,of_apply,sum_mul]
      rw [sum_comm]
      simp [OddGrid.Mixed.value,H,D,ite_mul,mul_ite,mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intros <;> ring
  let U := fun z : O a × Fin (b+(j+1)) => ∑ q, Mixed.term (idK a b) G c D z.1 q (.inl z.1) * y q ^ z.2.val
  let V := fun z : O b × Fin (a+(j+1)) => ∑ p, Mixed.term (idK a b) G c H p z.1 (.inr z.1) * x p ^ z.2.val
  refine ⟨Sum.elim V U,?_⟩
  funext i
  rcases i with i|i
  · simp only [moments,dual,mulVecLin_apply,fromBlocks_mulVec,Sum.elim_inl,Pi.add_apply,zero_mulVec,add_zero]
    rw [add_comm]
    change _ = (test G v _ _ _ _).mulVecLin H i
    rw [endpoint G v c (by omega) (by omega) supp.1]
    simp only [mulVec,dotProduct,transpose_apply,zeroA,zeroB,of_apply,
      Fintype.sum_prod_type,ite_mul,mul_ite,zero_mul,mul_zero,Function.comp_apply,
      Sum.elim_inr,Sum.elim_inl,one_mul,U,V,mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intros <;>
      simp [Mixed.term,hp] <;> apply sum_congr rfl <;> intros <;> ring
  · simp only [moments,dual,mulVecLin_apply,fromBlocks_mulVec,Sum.elim_inr,Pi.add_apply,zero_mulVec,zero_add]
    rw [add_comm]
    change _ = (test G v _ _ _ _).mulVecLin D i
    rw [endpoint G v c (by omega) (by omega) supp.2]
    simp only [mulVec,dotProduct,transpose_apply,zeroA,zeroB,of_apply,
      Fintype.sum_prod_type,ite_mul,mul_ite,zero_mul,mul_zero,Function.comp_apply,
      Sum.elim_inr,Sum.elim_inl,one_mul,U,V,mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intros <;>
      simp [Mixed.term,hq] <;> apply sum_congr rfl <;> intros <;> ring

lemma lower (hj : j < min a b) : s G j ≤ finrank (K a b) (sys G v j 1) := by
  have h : (⨆ c, pairs G j c) ≤ (sys G v j 1).map (join a b j) := by
    apply iSup_le
    intro c f hf
    have h : f ∈ LinearMap.range (join a b j) := by
      rw [presentation hj]
      exact mem_ker.mpr (sub_eq_zero.mpr hf.2.2)
    obtain ⟨u,rfl⟩ := h
    exact ⟨u,include_pair G v c hj hf,rfl⟩
  unfold s
  exact_mod_cast (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)

end
end Harborth.OddPairs.Paired
end
