import Harborth.Count.Odd.Moment
import Harborth.Count.Odd.Path
import Harborth.Count.Odd.Steps
import Harborth.Count.Even.Quotient

/-!
# The count for an odd grid and an odd third part: Division
Paper: Section `sec:count`, Proposition `prop:redfirst`.
Parts: Sources, Lift, MixedValues, MixedSupport, MixedSamples, Recover, PDivision, PFactor, PMoment,
PBound, Shift, Trace. Last result: `division`.
-/

/-! ### Sources -/
section
namespace Harborth.OddGrid
open Module Harborth.Lists.Positive.Filtration
open Harborth.EvenGrid (constant_dim mix)
noncomputable section
variable {a h d : ℕ} {Z : Type} [Field Z]
variable (φ : K a h →+* Z)

def rowsA (j : ℕ) := LinearMap.ker ((zeroA a h (a+1-j) (h-j)).map φ).mulVecLin
def rowsB (j : ℕ) := LinearMap.ker ((zeroB a h (a-j) (h+1-j)).map φ).mulVecLin

theorem rowsA_dim :
    (a+1)*h*(a+h+1) ≤ finrank Z (rowsA φ 0) + (2*a+1)*h := by
  let f := ((zeroA a h (a+1) h).map φ).mulVecLin
  have e := f.finrank_range_add_finrank_ker
  have u := (LinearMap.range f).finrank_le
  simp only [finrank_pi,Box,O,Fintype.card_prod,Fintype.card_fin] at e u
  change _ ≤ finrank Z (LinearMap.ker f) + _
  rw [mul_assoc,← e,add_comm]
  exact Nat.add_le_add_left u _

theorem rowsB_dim :
    a*(h+1)*(a+h+1) ≤ finrank Z (rowsB φ 0) + (2*h+1)*a := by
  let f := ((zeroB a h a (h+1)).map φ).mulVecLin
  have e := f.finrank_range_add_finrank_ker
  have u := (LinearMap.range f).finrank_le
  simp only [finrank_pi,Box,O,Fintype.card_prod,Fintype.card_fin] at e u
  change _ ≤ finrank Z (LinearMap.ker f) + _
  rw [mul_assoc,← e,add_comm]
  exact Nat.add_le_add_left u _

variable (u : O d → Z)
abbrev sourceA := space u (fun _ => rowsA φ 0) d
abbrev sourceB := space u (fun _ => rowsB φ 0) (d+1)

theorem sources (hu : Function.Injective u) :
    tau a h (2*d+1) + (a:ℤ)^2 ≤
      (finrank Z (sourceA φ u):ℤ) + finrank Z (sourceB φ u) := by
  rw [sourceA,sourceB,constant_dim hu (by omega),constant_dim hu (by omega)]
  have p := Nat.mul_le_mul_left d (rowsA_dim φ)
  have q := Nat.mul_le_mul_left (d+1) (rowsB_dim φ)
  zify at p q
  have half (x : ℕ) : (2*x+1)*(2*d+1)/2 = 2*x*d + x + d := by
    rw [show (2*x+1)*(2*d+1) = 2*(2*x*d+x+d)+1 by ring]
    omega
  rw [tau,half,half]
  push_cast
  linarith only [p,q]

theorem initial_of_mixed (hu : Function.Injective u)
    (B : B1 a h (2*d+1)) (p q : ℕ → ℕ → ℤ)
    (rank : (finrank Z (sourceA φ u):ℤ) + finrank Z (sourceB φ u) ≤
      mix B (ix a h) + (p 0 d + q 0 (d+1))) :
    excess B + outer B + (a:ℤ)^2 - (p 0 d + q 0 (d+1)) ≤ gap B := by
  rw [gap_exact]
  linarith only [sources φ u hu,rank]

end
end Harborth.OddGrid
end

/-! ### Lift -/
section
namespace Harborth.OddGrid
open Module LinearMap Harborth.Lists.Positive.Filtration
open Harborth.EvenGrid (bound_pair mix eval_step graphs dualGraphs)
open Harborth.Common (A F)
noncomputable section
variable {Z : Type} [Field Z]

section
variable {I V W : Type} [Fintype I] [AddCommGroup V] [Module Z V] [FiniteDimensional Z V]
  [AddCommGroup W] [Module Z W] [FiniteDimensional Z W]

theorem rank_pair (w : I → Z) (hw : ∀ i, w i ≠ 0) (f : V →ₗ[Z] (I → Z)) (g : W →ₗ[Z] (I → Z))
    (hz : ∀ x y, ∑ i, w i * f x i * g y i = 0) :
    finrank Z V + finrank Z W ≤ Fintype.card I + (finrank Z (ker f) + finrank Z (ker g)) := by
  have l := bound_pair w (LinearMap.range f) (LinearMap.range g) hw LinearMap.id (by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact hz x y)
  rw [LinearMap.ker_id,inf_bot_eq,inf_bot_eq,finrank_bot,add_zero,add_zero] at l
  have e := f.finrank_range_add_finrank_ker
  have t := g.finrank_range_add_finrank_ker
  omega
end

variable {a h d : ℕ}
abbrev SideA (a h j : ℕ) := Box (a+1-j) (h-j) (a+h+1)
abbrev SideB (a h j : ℕ) := Box (a-j) (h+1-j) (a+h+1)

variable [Algebra F Z] [Infinite Z]
variable (B : B1 a h (2*d+1)) (v : O d) (t : A (k a h) → Z) (u : O d → Z)
variable (φ : K a h →+* Z)
variable (U : ∀ j, O d → Submodule Z (SideA a h j → Z))
variable (V : ∀ j, O d → Submodule Z (SideB a h j → Z))
variable {I : Type} [Fintype I]
variable (w : I → Z) (f : sourceA φ u →ₗ[Z] (I → Z)) (g : sourceB φ u →ₗ[Z] (I → Z))

structure RowData : Prop where
  card : (Fintype.card I : ℤ) = mix B (ix a h)
  nonzero : ∀ i, w i ≠ 0
  orth : ∀ x y, ∑ i, w i * f x i * g y i = 0
  kerA : (finrank Z (ker f) : ℤ) ≤ D u (U 0) d
  kerB : (finrank Z (ker g) : ℤ) ≤ D u (V 0) (d+1)
  incA : ∀ j ≤ min a h, ∀ c, U j c ≤ upA B v φ j
  incB : ∀ j ≤ min a h, ∀ c, V j c ≤ upB B v φ j
  diagonal : ∀ j ≤ min a h, ∀ i ≤ d, 0 < i → D u (U j) i + D u (V j) i ≤
    D u (U (j+1)) i + D u (V (j+1)) i +
    (D u (graphs ((cut B).cells.block t v)) i + D u (dualGraphs ((cut B).cells.block t v)) i)

theorem row_steps (hu : Function.Injective u) (r : RowData B v t u φ U V w f g) :
    Steps B v t u φ (fun j => D u (U j)) (fun j => D u (V j)) where
  initial := by
    apply initial_of_mixed φ u hu B (fun j => D u (U j)) (fun j => D u (V j))
    have h := rank_pair w r.nonzero f g r.orth
    have e := (Nat.cast_le (α:=ℤ)).mpr h
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,r.card] at e
    exact e.trans (add_le_add le_rfl (add_le_add r.kerA r.kerB))
  top := fun j _ => by simp only [D_zero,add_zero]
  terminal := by
    intro i _
    have ha : IsEmpty (SideA a h (min a h+1)) := ⟨fun x => by
      have hx := x.1.isLt
      have hy := x.2.1.isLt
      omega⟩
    have hb : IsEmpty (SideB a h (min a h+1)) := ⟨fun x => by
      have hx := x.1.isLt
      have hy := x.2.1.isLt
      omega⟩
    simp only [D,finrank_zero_of_subsingleton,Nat.cast_zero,zero_add]
  evalA := fun j hj _ hi => eval_step hu _ _ (r.incA j hj) (by omega)
  evalB := fun j hj _ hi => eval_step hu _ _ (r.incB j hj) (by omega)
  diag := r.diagonal

end
end Harborth.OddGrid
end

/-! ### MixedValues -/
section
namespace Harborth.OddGrid.Mixed
open Finset Matrix Harborth.Chains.Pencil
open Harborth.Common (F weight)
noncomputable section
variable {a h n l m L M j : ℕ} {Z : Type} [Field Z] (φ : K a h →+* Z)
variable (B : B1 a h n) (b : Fin n)

abbrev Coef (l m a h : ℕ) (Z : Type) := Box l m (a+h+1) → Z

def value (f : Coef l m a h Z) (p : O a) (q : O h) (r : T a h) :=
  ∑ i, f i * (φ (x p) ^ i.1.val) * (φ (y q) ^ i.2.1.val) * (φ (lam r) ^ i.2.2.val)

theorem vanA {f : Coef l m a h Z}
    (hf : f ∈ LinearMap.ker ((zeroA a h l m).map φ).mulVecLin) (p : O a) (q : O h) :
    value φ f p q (.inl p) = 0 := by
  let U := ((zeroA a h l m).map φ).mulVecLin f
  have hU : U = 0 := hf
  have e : value φ f p q (.inl p) =
      ∑ r : Fin m, (φ (y q)) ^ r.val * U (p,r) := by
    simp only [U,mulVecLin_apply,mulVec,dotProduct,zeroA,of_apply,Matrix.map_apply,
      apply_ite φ,map_zero,map_mul,map_pow,mul_sum,ite_mul,mul_ite,zero_mul,mul_zero]
    rw [sum_comm]
    unfold value
    apply sum_congr rfl
    intro i _
    rw [sum_ite_eq' _ i.2.1]
    simp only [mem_univ,if_true]
    ring
  simp [e,hU]

theorem vanB {f : Coef l m a h Z}
    (hf : f ∈ LinearMap.ker ((zeroB a h l m).map φ).mulVecLin) (p : O a) (q : O h) :
    value φ f p q (.inr q) = 0 := by
  let U := ((zeroB a h l m).map φ).mulVecLin f
  have hU : U = 0 := hf
  have e : value φ f p q (.inr q) =
      ∑ r : Fin l, (φ (x p)) ^ r.val * U (q,r) := by
    simp only [U,mulVecLin_apply,mulVec,dotProduct,zeroB,of_apply,Matrix.map_apply,
      apply_ite φ,map_zero,map_mul,map_pow,mul_sum,ite_mul,mul_ite,zero_mul,mul_zero]
    rw [sum_comm]
    unfold value
    apply sum_congr rfl
    intro i _
    rw [sum_ite_eq' _ i.1]
    simp only [mem_univ,if_true]
    ring
  simp [e,hU]

def term (f : Coef l m a h Z) (p : O a) (q : O h) (r : T a h) :=
  φ (weight (x (h:=h)) p * weight (y (a:=a)) q * weight lam r * mask B b p q r) *
    value φ f p q r

theorem eval_moments (f : Coef l m a h Z) (g : Box L M (a+h+1)) :
    ((test B b l m L M).map φ).mulVecLin f g =
    ∑ p : O a, ∑ q : O h, ∑ r : T a h, term φ B b f p q r *
      φ (x p) ^ g.1.val * φ (y q) ^ g.2.1.val * φ (lam r) ^ g.2.2.val := by
  simp only [mulVecLin_apply,mulVec,dotProduct,test,of_apply,Matrix.map_apply,map_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp only [term,value,mul_sum,sum_mul,map_mul,map_pow,pow_add]
  apply sum_congr rfl
  intro i _
  ring

def supported (l m : ℕ) : Submodule Z (Coef l m a h Z) where
  carrier := { f | ∀ p q r, r ≠ .inl p → r ≠ .inr q → B.bit (.inl (p,q)) (starC b r) = 1 →
    value φ f p q r = 0 }
  zero_mem' := by intros p q r _ _ _; simp [value]
  add_mem' := by
    intro f g hf hg p q r e d z
    simpa only [value,Pi.add_apply,add_mul,sum_add_distrib,add_zero] using
      congrArg₂ (· + ·) (hf p q r e d z) (hg p q r e d z)
  smul_mem' := by
    intro c f hf p q r e d z
    simpa only [value,Pi.smul_apply,smul_eq_mul,mul_sum,← mul_assoc,mul_zero] using
      congrArg (c * ·) (hf p q r e d z)

theorem off {f : Coef l m a h Z} (hf : f ∈ supported φ B b l m)
    (p : O a) (q : O h) (r : T a h) (e : r ≠ .inl p) (g : r ≠ .inr q) :
    term φ B b f p q r = 0 := by
  rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide) (B.bit (.inl (p,q)) (starC b r)) with hz|hz
  · simp [term,mask,hz]
  simp [term,hf p q r e g hz]

end
end Harborth.OddGrid.Mixed
end

/-! ### MixedSupport -/
section
namespace Harborth.OddGrid.Mixed
open Finset Matrix
noncomputable section
variable {a h n j : ℕ} {Z : Type} [Field Z] (φ : K a h →+* Z)
variable (B : B1 a h n) (b c : Fin n)

def localA (j : ℕ) (v : Fin n) := supported φ B v (a+1-j) (h-j) ⊓ rowsA φ j
def localB (j : ℕ) (v : Fin n) := supported φ B v (a-j) (h+1-j) ⊓ rowsB φ j

theorem includeA (hj : j ≤ min a h) : localA φ B j c ≤ upA B b φ j := by
  intro f hf
  refine ⟨hf.2,fun z => ∑ p, term φ B c f p z.1 (.inr z.1) * φ (x p) ^ z.2.val,?_⟩
  funext i
  rw [hub_test B c b (a+1-j) (h-j) (a+j) (h+1+j) (by omega) (by omega),eval_moments]
  have reduce (p : O a) (q : O h) (r : T a h) (e : r ≠ .inr q) :
      term φ B c f p q r = 0 := by
    by_cases g : r = .inl p
    · simp [term,g,vanA φ hf.2 p q]
    exact off φ B c hf.1 p q r g e
  simp only [mulVecLin_apply,mulVec,dotProduct,zeroB,transpose_apply,of_apply,Matrix.map_apply,
    apply_ite φ,map_zero,map_mul,map_pow,Fintype.sum_prod_type,ite_mul,zero_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [sum_ite_eq' _ i.1]
  simp only [mem_univ,if_true,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [sum_eq_single (.inr q)]
  · ring
  · intros r _ e; simp [reduce p q r e]
  · simp

theorem includeB (hj : j ≤ min a h) : localB φ B j c ≤ upB B b φ j := by
  intro f hf
  refine ⟨hf.2,fun z => ∑ q, term φ B c f z.1 q (.inl z.1) * φ (y q) ^ z.2.val,?_⟩
  funext i
  rw [hub_test B c b (a-j) (h+1-j) (a+1+j) (h+j) (by omega) (by omega),eval_moments]
  have reduce (p : O a) (q : O h) (r : T a h) (e : r ≠ .inl p) :
      term φ B c f p q r = 0 := by
    by_cases g : r = .inr q
    · simp [term,g,vanB φ hf.2 p q]
    exact off φ B c hf.1 p q r e g
  simp only [mulVecLin_apply,mulVec,dotProduct,zeroA,transpose_apply,of_apply,Matrix.map_apply,
    apply_ite φ,map_zero,map_mul,map_pow,Fintype.sum_prod_type,ite_mul,zero_mul]
  apply sum_congr rfl
  intro p _
  rw [sum_ite_eq' _ i.2.1]
  simp only [mem_univ,if_true,mul_sum]
  apply sum_congr rfl
  intro q _
  rw [sum_eq_single (.inl p)]
  · ring
  · intros r _ e; simp [reduce p q r e]
  · simp

end
end Harborth.OddGrid.Mixed
end

/-! ### MixedSamples -/
section
namespace Harborth.OddGrid.Mixed
open Finset Polynomial Module Harborth.Lists.Positive.Filtration
open Harborth.Chains.Pencil (starC)
open Harborth.Common (weight)
open Harborth.EvenGrid (mix hit)
open scoped Classical
noncomputable section
variable {a h n : ℕ} {Z : Type} [Field Z] (φ : K a h →+* Z)
variable (B : B1 a h n) (u : Fin n → Z)
abbrev Places (a h n : ℕ) := Fin n × O a × O h × T a h

def marks := univ.filter fun z : Places a h n =>
  z.2.2.2 ≠ .inl z.2.1 ∧ z.2.2.2 ≠ .inr z.2.2.1 ∧
    B.bit (.inl (z.2.1,z.2.2.1)) (starC z.1 z.2.2.2) = 1

theorem sep (p : O a) (q : O h) (c : Fin n) (r : T a h) :
    Independent (.inl (p,q)) (starC c r) ↔ r ≠ .inl p ∧ r ≠ .inr q := by
  cases r <;> simp [Independent,starC,ends,ne_comm]

theorem marks_card : ((marks B).card:ℤ) = mix B (ix a h) := by
  simp only [marks,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,
    Fintype.sum_prod_type,mix,hit,EvenGrid.edge,sep,and_assoc]
  conv_rhs =>
    enter [2,p,2,q]
    rw [sum_comm]
  conv_rhs =>
    enter [2,p]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [← (ix a h).sum_comp]

variable {l m : ℕ}
def samples : Coef l m a h (Polynomial Z) →ₗ[Z] (↥(marks B) → Z) where
  toFun f z := value φ (ev (u z.val.1) f) z.val.2.1 z.val.2.2.1 z.val.2.2.2
  map_add' f g := by
    funext z
    simp only [map_add,value,Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' c f := by
    funext z
    simp only [map_smul,value,Pi.smul_apply,smul_eq_mul,mul_sum,RingHom.id_apply,← mul_assoc]

theorem ker_samples (f : Coef l m a h (Polynomial Z)) :
    f ∈ LinearMap.ker (samples φ B u) ↔ ∀ c, ev (u c) f ∈ supported φ B c l m := by
  rw [LinearMap.mem_ker,funext_iff]
  constructor
  · intro h c p q r hp hq he
    exact h ⟨(c,p,q,r),mem_filter.mpr ⟨mem_univ _,hp,hq,he⟩⟩
  · rintro h ⟨⟨c,p,q,r⟩,hz⟩
    obtain ⟨hp,hq,he⟩ := (mem_filter.mp hz).2
    exact h c p q r hp hq he

theorem kernels (W : Submodule Z (Coef l m a h Z)) (t : ℕ) :
    (finrank Z (LinearMap.ker ((samples φ B u).domRestrict (space u (fun _ => W) t))):ℤ) =
    D u (fun c => supported φ B c l m ⊓ W) t := by
  let S := space u (fun _ => W) t
  have eq : (LinearMap.ker ((samples φ B u).domRestrict S)).map S.subtype =
      space u (fun c => supported φ B c l m ⊓ W) t := by
    apply Submodule.ext
    intro f
    constructor
    · rintro ⟨p,hp,rfl⟩
      have z := (ker_samples φ B u p.val).mp hp
      exact mem_space.mpr ⟨(mem_space.mp p.property).1,fun c => ⟨z c,(mem_space.mp p.property).2 c⟩⟩
    · intro hf
      obtain ⟨b,z⟩ := mem_space.mp hf
      have r : f ∈ S := mem_space.mpr ⟨b,fun c => (z c).2⟩
      exact ⟨⟨f,r⟩,(ker_samples φ B u f).mpr (fun c => (z c).1),rfl⟩
  rw [D,← eq,Submodule.finrank_map_subtype_eq]

def scale (z : Places a h n) :=
  weight u z.1 * φ (weight (x (h:=h)) z.2.1 * weight (y (a:=a)) z.2.2.1 * weight lam z.2.2.2)

theorem scale_ne [CharP Z 2] (hu : Function.Injective u) (z : Places a h n) :
    scale φ u z ≠ 0 := by
  unfold scale
  apply mul_ne_zero (Common.Ordered.weight_nonzero hu _)
  exact (map_ne_zero_iff φ φ.injective).mpr
    (mul_ne_zero (mul_ne_zero (Common.Ordered.weight_nonzero xin _)
      (Common.Ordered.weight_nonzero yin _)) (Common.Ordered.weight_nonzero lin _))

end
end Harborth.OddGrid.Mixed
end

/-! ### Recover -/
section
namespace Harborth.OddGrid.Mixed
open Finset
open Harborth.EvenGrid (recover)
noncomputable section
variable {a d l m : ℕ} {Z : Type} [Field Z] (φ : K a d →+* Z)
theorem values_inj (hl : l ≤ 2*a+1) (hm : m ≤ 2*d+1) {f : Coef l m a d Z} (h : ∀ p q r, value φ f p q r = 0) :
    f = 0 := by
  have zz (p : O a) (q : O d) := recover (φ.injective.comp lin) (m:=a+d+1)
    (by simp [T,O]; omega)
    (fun r => ∑ i, ∑ l, f (i,l,r) * φ (x p) ^ i.val * φ (y q) ^ l.val) (by
      intro r
      rw [← h p q r]
      simp only [value,Fintype.sum_prod_type,sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm)
  have yy (p : O a) (r : Fin (a+d+1)) := recover (φ.injective.comp yin) (m:=m)
    (by simp [O]; omega) (fun l => ∑ i, f (i,l,r) * φ (x p) ^ i.val) (by
      intro q
      simp only [sum_mul]
      rw [sum_comm]
      exact congrFun (zz p q) r)
  funext z
  exact congrFun (recover (φ.injective.comp xin) (m:=l)
    (by simp [O]; omega) (fun i => f (i,z.2)) fun p => congrFun (yy p z.2.2) z.2.1) z.1

theorem recoverA (hm : m ≤ 2*d+1) {f : Coef l m a d Z} (h : ∀ p q, value φ f p q (.inl p) = 0) :
    f ∈ LinearMap.ker ((zeroA a d l m).map φ).mulVecLin := by
  apply LinearMap.mem_ker.mpr
  funext x
  refine congrFun (g:=0) (f:=fun i => ((zeroA a d l m).map φ).mulVecLin f (x.1,i)) ?_ x.2
  apply recover (φ.injective.comp yin) (by simp [O]; omega)
  intro q
  rw [← h x.1 q]
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,zeroA,Matrix.of_apply,Matrix.map_apply,
    apply_ite φ,map_zero,map_mul,map_pow,Function.comp_apply,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  unfold value
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq' _ i.2.1]
  simp only [mem_univ,if_true]
  ring

theorem recoverB (hl : l ≤ 2*a+1) {f : Coef l m a d Z} (h : ∀ p q, value φ f p q (.inr q) = 0) :
    f ∈ LinearMap.ker ((zeroB a d l m).map φ).mulVecLin := by
  apply LinearMap.mem_ker.mpr
  funext x
  refine congrFun (g:=0) (f:=fun i => ((zeroB a d l m).map φ).mulVecLin f (x.1,i)) ?_ x.2
  apply recover (φ.injective.comp xin) (by simp [O]; omega)
  intro p
  rw [← h p x.1]
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,zeroB,Matrix.of_apply,Matrix.map_apply,
    apply_ite φ,map_zero,map_mul,map_pow,Function.comp_apply,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  unfold value
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq' _ i.1]
  simp only [mem_univ,if_true]
  ring

end
end Harborth.OddGrid.Mixed
end

/-! ### PDivision -/
section
namespace Harborth.OddGrid.PDiv
open Finset Module LinearMap
open Harborth.Common (A BoxIndex)
open Harborth.EvenGrid (recover)
noncomputable section
variable {Z : Type} [Field Z] {k : ℕ}
abbrev Rect (k : ℕ) := Fin (k+1) × Fin k

def rx (hk : 2 ≤ k) (i : BoxIndex k) : Rect k :=
  (⟨i.1.val+1,by omega⟩,⟨i.2.val,by omega⟩)
def ry (hk : 2 ≤ k) (i : BoxIndex k) : Rect k :=
  (⟨i.1.val,by omega⟩,⟨i.2.val+1,by omega⟩)

variable (hk : 2 ≤ k)
def raise (Z : Type) [Field Z] (hk : 2 ≤ k) : (BoxIndex k → Z) →ₗ[Z] (Rect k → Z) where
  toFun f := ∑ i, (Pi.single (rx hk i) (f i) + Pi.single (ry hk i) (f i))
  map_add' := by
    intro f g
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply,Pi.single_add]; abel
  map_smul' := by
    intro c f
    funext z
    simp [Finset.sum_apply,Pi.single_apply,mul_sum,mul_add,mul_ite]

theorem inject : Function.Injective (raise Z hk) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro f z
  by_contra nz
  let V := univ.filter (fun i => f i ≠ 0)
  obtain ⟨i,hi,mini⟩ := exists_min_image V (fun i => i.1.val) (by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
    exact ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩)
  have h := congrFun z (ry hk i)
  simp only [raise,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.add_apply,
    Pi.single_apply,Pi.zero_apply] at h
  have nx (j : BoxIndex k) : (if ry hk i = rx hk j then f j else 0) = 0 := by
    split
    · next e =>
      by_contra h
      have t := mini j (mem_filter.mpr ⟨mem_univ j,h⟩)
      have q := congrArg (fun s : Rect k => s.1.val) e
      change i.1.val = j.1.val+1 at q
      omega
    · rfl
  have hy : Function.Injective (ry hk) := by
    rintro ⟨i,j⟩ ⟨s,t⟩ e
    simp [ry,Fin.ext_iff] at e
    exact Prod.ext (Fin.ext e.1) (Fin.ext e.2)
  simp only [nx,zero_add,hy.eq_iff,sum_ite_eq,mem_univ,if_true] at h
  exact (mem_filter.mp hi).2 h

def collapse (i : Rect k) : A k := ⟨i.1.val + i.2.val,by omega⟩
def trace (Z : Type) [Field Z] (k : ℕ) : (Rect k → Z) →ₗ[Z] (A k → Z) where
  toFun f := ∑ i, Pi.single (OddGrid.PDiv.collapse i) (f i)
  map_add' := by intros; simp [Pi.single_add,sum_add_distrib]
  map_smul' := by intros; funext z; simp [Finset.sum_apply,Pi.single_apply,mul_sum,mul_ite]

theorem trace_single (i : Rect k) (x : Z) :
    trace Z k (Pi.single i x) = Pi.single (OddGrid.PDiv.collapse i) x := by
  change ∑ r : Rect k, (Pi.single (OddGrid.PDiv.collapse r) ((Pi.single i x : Rect k → Z) r) : A k → Z) = _
  rw [sum_eq_single i]
  · simp
  · intro r _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem trace_surj : Function.Surjective (trace Z k) := by
  have hc : Function.Surjective (OddGrid.PDiv.collapse (k:=k)) := by
    intro t
    refine ⟨(⟨min t.val k,by omega⟩,⟨t.val-k,by omega⟩),?_⟩
    apply Fin.ext
    simp only [OddGrid.PDiv.collapse]
    omega
  choose v hv using hc
  intro g
  refine ⟨∑ r, Pi.single (v r) (g r),?_⟩
  simp only [map_sum,OddGrid.PDiv.trace_single,hv]
  funext r
  simp [Finset.sum_apply,Pi.single_apply]

variable [CharP Z 2]
theorem division : ker (trace Z k) = LinearMap.range (raise Z hk) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨f,rfl⟩
    apply mem_ker.mpr
    simp only [raise,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_add,OddGrid.PDiv.trace_single]
    refine sum_eq_zero fun i _ => ?_
    have e : OddGrid.PDiv.collapse (rx hk i) = OddGrid.PDiv.collapse (ry hk i) := by
      apply Fin.ext
      simp only [OddGrid.PDiv.collapse,rx,ry]
      omega
    rw [e]
    funext r
    rw [Pi.add_apply,CharTwo.add_self_eq_zero,Pi.zero_apply]
  · rw [finrank_range_of_inj (inject hk)]
    have t := (trace Z k).finrank_range_add_finrank_ker
    rw [range_eq_top.mpr OddGrid.PDiv.trace_surj,finrank_top,finrank_pi,finrank_pi] at t
    rw [finrank_pi]
    have e : Fintype.card (A k) + Fintype.card (BoxIndex k) = Fintype.card (Rect k) := by
      simp only [A,BoxIndex,Rect,Fintype.card_prod,Fintype.card_fin]
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [show 2+m-1+1=2+m by omega,show 2+m-2+1=m+1 by omega]
      ring
    exact le_of_eq (Nat.add_left_cancel (t.trans e.symm))

end
end Harborth.OddGrid.PDiv
end

/-! ### PFactor -/
section
namespace Harborth.OddGrid.PDiv
open Finset Module Polynomial
open Harborth.Common (A BoxIndex BipTable F weight)
open Harborth.Lists.Positive.Filtration
open Harborth.EvenGrid.TraceSystem
noncomputable section
variable {k n t : ℕ} {Z : Type} [Field Z] [Algebra F Z] [CharP Z 2]
variable (B : BipTable k (Fin n)) (l : A k → Z) (y : Fin n → Z) (b : Fin n)
abbrev Source (B : BipTable k (Fin n)) (l : A k → Z) (y : Fin n → Z) (b : Fin n) (t : ℕ) :=
  ↥(Pspace B l y b l t)
variable (f : Source B l y b t)

def leftCoeff (e : Fin t) : Source B l y b t →ₗ[Z] (Rect k → Z) where
  toFun v i := (v.val (.inl (i.2,e))).coeff i.1.val
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

omit [CharP Z 2] in
theorem entry (e : Fin t) (r : A k) (s : Z) :
    (∑ i : Rect k, leftCoeff B l y b e f i * l r ^ i.1.val * s ^ i.2.val) =
      ∑ j : Fin k, s ^ j.val * (f.val (.inl (j,e))).eval (l r) := by
  have h (j : Fin k) : (f.val (.inl (j,e))).degree < ↑(k+1) :=
    lt_of_lt_of_le (mem_box.mp (mem_space.mp f.property).1 _) (by norm_cast;omega)
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [← sum_mul,mul_comm (s^j.val)]
  exact congrArg (· * s ^ j.val)
    (eval_eq_sum_degreeLTEquiv (mem_degreeLT.mpr (h j)) (l r)).symm

omit [CharP Z 2] in
theorem zero_trace (hl : Function.Injective l) (e : Fin t) :
    trace Z k (leftCoeff B l y b e f) = 0 := by
  apply EvenGrid.recover hl (m:=2*k) (by simp [A])
  intro r
  have z := ((mem_P B l y b r _).mp ((mem_space.mp f.property).2 r)).1 e
  simp only [ev_apply] at z
  rw [← entry B l y b f e r (l r)] at z
  refine Eq.trans ?_ z
  simp only [trace,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [Pi.single_apply,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,collapse,pow_add,mul_assoc]

variable (hk : 2 ≤ k)
def unpack (Z : Type) [Field Z] (hk : 2 ≤ k) :=
  Classical.choose ((raise Z hk).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (inject hk)))

omit [CharP Z 2] [Algebra F Z] in
theorem unpack_raise (w : BoxIndex k → Z) : unpack Z hk (raise Z hk w) = w :=
  LinearMap.congr_fun (Classical.choose_spec ((raise Z hk).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (inject hk)))) w

def quot (t : ℕ) (hk : 2 ≤ k) : Source B l y b t →ₗ[Z] (Fin t × BoxIndex k → Z) where
  toFun v i := unpack Z hk (leftCoeff B l y b i.1 v) i.2
  map_add' := by intro v w; funext i; simp
  map_smul' := by intro c v; funext i; simp

theorem raised (hl : Function.Injective l) (e : Fin t) :
    raise Z hk (fun i => quot B l y b t hk f (e,i)) = leftCoeff B l y b e f := by
  have h := LinearMap.mem_ker.mpr (zero_trace B l y b f hl e)
  rw [division hk] at h
  obtain ⟨v,hv⟩ := h
  change raise Z hk (unpack Z hk (leftCoeff B l y b e f)) = _
  rw [← hv,unpack_raise]

theorem factor (hl : Function.Injective l) (e : Fin t) (r s : A k) :
    ∑ j : Fin k, l s ^ j.val * (f.val (.inl (j,e))).eval (l r) =
      (l r + l s) * ∑ i : BoxIndex k, quot B l y b t hk f (e,i) *
        l r ^ i.1.val * l s ^ i.2.val := by
  rw [← entry,← raised B l y b f hk hl]
  simp only [raise,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.add_apply,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [add_mul,sum_add_distrib,Pi.single_apply,ite_mul,zero_mul,sum_ite_eq',
    mem_univ,if_true,rx,ry,pow_succ]
  ring

end
end Harborth.OddGrid.PDiv
end

/-! ### PMoment -/
section
namespace Harborth.OddGrid.PDiv
open Finset Module Polynomial Harborth.Lists.Positive.Filtration
open Harborth.Common (A BoxIndex BipTable F weight)
open Harborth.EvenGrid.TraceSystem
noncomputable section
variable {k n t : ℕ} {Z : Type} [Field Z] [Algebra F Z] [CharP Z 2]
variable (B : BipTable k (Fin n)) (l : A k → Z) (y : Fin n → Z) (b : Fin n) (hk : 2 ≤ k)

theorem injP (hl : Function.Injective l) : Function.Injective (quot B l y b t hk) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hz
  have z (r : A k) (e : Fin t) :
      (fun j : Fin k => (f.val (.inl (j,e))).eval (l r)) = 0 := by
    apply EvenGrid.recover hl (by simp [Common.A]; omega)
    intro s
    simpa only [hz,Pi.zero_apply,zero_mul,sum_const_zero,mul_zero,mul_comm] using
      factor B l y b f hk hl e r s
  apply Subtype.ext
  obtain ⟨hw,hp⟩ := mem_space.mp f.property
  apply box_zero_of_le hl hw (by simp [Common.A]; omega)
  intro r
  have p (j : Left k t) : ev (l r) f.val (.inl j) = 0 := congrFun (z r j.2) j.1
  funext i
  cases i with
  | inl j => exact p j
  | inr j =>
    simpa only [diff,p,mul_zero,sum_const_zero,zero_add,Pi.zero_apply] using
      ((mem_P B l y b r _).mp (hp r)).2 j

def moment (f : Source B l y b t) (i : Fin (n-t)) (g : BoxIndex k) :=
  ∑ r, weight l r * l r ^ g.2.val *
    First B l y b f.val r (⟨g.1.val,by omega⟩,i)

theorem moment_zero (hl : Function.Injective l) (f : Source B l y b t)
    (i : Fin (n-t)) (g : BoxIndex k) : moment B l y b hk f i g = 0 := by
  let j : Right k n t := (⟨g.1.val,by omega⟩,i)
  have eq (r : A k) : First B l y b f.val r j = (f.val (.inr j)).eval (l r) :=
    CharTwo.add_eq_zero.mp (((mem_P B l y b r _).mp ((mem_space.mp f.property).2 r)).2 j)
  change ∑ r, weight l r * l r ^ g.2.val * First B l y b f.val r j = 0
  simp_rw [eq]
  exact low_mu l (by omega) hl (mem_box.mp (mem_space.mp f.property).1 _) _ (by omega)

theorem expand_first (hl : Function.Injective l) (f : Source B l y b t)
    (r : A k) (i : Right k n t) :
    First B l y b f.val r i =
      ∑ c, ∑ s, ∑ e : Fin t, weight y c * y c ^ i.2.val * weight l s * l s ^ i.1.val *
        algebraMap F Z (B.R (r,b) (s,c)) * y c ^ e.val * ((l r + l s) *
          ∑ j : BoxIndex k, quot B l y b t hk f (e,j) * l r ^ j.1.val * l s ^ j.2.val) := by
  simp only [First,EvenGrid.TraceSystem.coeff,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← factor B l y b f hk hl,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

end
end Harborth.OddGrid.PDiv
end

/-! ### PBound -/
section
namespace Harborth.EvenGrid.TraceSystem
open Common Finset Matrix Module Harborth.Lists.Positive.Filtration
open Harborth.OddGrid.PDiv (Source moment moment_zero expand_first quot injP)
open Harborth.Tournaments Harborth.Detectors
noncomputable section
variable {k n t : ℕ} {Z : Type} [Field Z] [Algebra F Z] [CharP Z 2]
variable (B : BipTable k (Fin n)) (l : A k → Z) (y : Fin n → Z) (b : Fin n)

set_option maxHeartbeats 800000 in
theorem matrixP (hk : 2 ≤ k) (hl : Function.Injective l) (f : Source B l y b t)
    (i : Fin (n-t)) (g : BoxIndex k) :
    moment B l y b hk f i g = (mat y (B.cells.block l b) t (n-t)).mulVecLin
      (quot B l y b t hk f) (i,g) := by
  simp only [moment,expand_first B l y b hk hl,mulVecLin_apply,mulVec,dotProduct,mat,of_apply,
    BipTable.cells,Cells.block,phi,sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [Fintype.sum_prod_type]
  conv_rhs =>
    enter [2,e]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  conv_rhs =>
    enter [2,e]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  conv_rhs =>
    enter [2,e]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun e _ => sum_congr rfl fun j _ => ?_
  simp only [pow_add,weight_eq,lagWt_eq_lagrangeWeight]
  ring

theorem boundP (hk : 2 ≤ k) (hl : Function.Injective l) (hy : Function.Injective y) (ht : t ≤ n) :
    (finrank Z (Pspace B l y b l t):ℤ) ≤ D y (graphs (B.cells.block l b)) t := by
  let M := B.cells.block l b
  let A := mat y M t (n-t)
  let e := quot B l y b t hk
  have sub : LinearMap.range e ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext w
    exact (matrixP B l y b hk hl v w.1 w.2).symm.trans
      (moment_zero B l y b hk hl v w.1 w.2)
  have hd := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj (injP B l y b hk hl)] at hd
  change _ ≤ D y (fun i => graph (M i).mulVecLin) t
  rw [← rect_nullity y _ hy ht,matrix_nullity y M]
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank,finrank_pi,Fintype.card_prod,Fintype.card_fin] at h
  change _ ≤ _ - (A.rank:ℤ)
  refine le_trans (Int.ofNat_le.mpr hd) ?_
  rw [le_sub_iff_add_le,add_comm]
  exact_mod_cast le_of_eq h

theorem beforeP (x : A k → Z) (hg : ∀ i, y i ∈ ground l) (hx : AlgebraicIndependent F (Sum.elim x l))
    (hk : 2 ≤ k) (hl : Function.Injective l) (hy : Function.Injective y) (ht : t ≤ n) :
    (finrank Z (Pspace B l y b x t):ℤ) ≤ D y (graphs (B.cells.block l b)) t :=
  le_trans (Int.ofNat_le.mpr (specializeP B l y b x hg hx t)) (boundP B l y b hk hl hy ht)

end
end Harborth.EvenGrid.TraceSystem
end

/-! ### Shift -/
section
namespace Harborth.OddGrid.Mixed
open Finset Module
noncomputable section
variable {l m k j n : ℕ}
def raiseX (i : Box (l-(j+1)) (m-(j+1)) k) : Box (l-j) (m-j) k :=
  (⟨i.1.val+1,by omega⟩,⟨i.2.1.val,by omega⟩,i.2.2)
def raiseY (i : Box (l-(j+1)) (m-(j+1)) k) : Box (l-j) (m-j) k :=
  (⟨i.1.val,by omega⟩,⟨i.2.1.val+1,by omega⟩,i.2.2)
def shift (Z : Type) [Field Z] (l m k j : ℕ) : (Box (l-(j+1)) (m-(j+1)) k → Z) →ₗ[Z] (Box (l-j) (m-j) k → Z) where
  toFun f := ∑ i, (Pi.single (raiseX i) (f i) + Pi.single (raiseY i) (f i))
  map_add' := by
    intro f g
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply,Pi.single_add]
    abel
  map_smul' := by
    intro c f
    funext z
    simp [Finset.sum_apply,Pi.single_apply,mul_sum,mul_add,mul_ite]

variable {a h : ℕ} {Z : Type} [Field Z] (φ : K a h →+* Z)

theorem value_shift (f : Coef (l-(j+1)) (m-(j+1)) a h Z) (p : O a) (q : O h) (z : T a h) :
    value φ (shift Z l m (a+h+1) j f) p q z = (φ (x p) + φ (y q))*value φ f p q z := by
  simp only [value,shift,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.add_apply,
    sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [add_mul,sum_add_distrib,Pi.single_apply,ite_mul,zero_mul,sum_ite_eq',
    mem_univ,if_true,raiseX,raiseY,pow_succ]
  ring

theorem sep_nodes (p : O a) (q : O h) : φ (x p) + φ (y q) ≠ 0 := by
  rw [← map_add]
  apply (map_ne_zero_iff φ φ.injective).mpr
  rw [Ne,CharTwo.add_eq_zero]
  intro eq
  unfold x y at eq
  have e := (independent a h).injective eq
  simp at e

theorem shift_inj (φ : K a h →+* Z) (hl : l ≤ 2*a+1) (hm : m ≤ 2*h+1) :
    Function.Injective (shift Z l m (a+h+1) j) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f z
  apply values_inj φ (by omega) (by omega)
  intro p q r
  refine (mul_eq_zero.mp ?_).resolve_left (sep_nodes φ p q)
  rw [← value_shift φ (l:=l) (m:=m) (j:=j),z]
  simp [value]

variable {B : B1 a h n} {c : Fin n}
theorem support_shift {f : Coef (l-(j+1)) (m-(j+1)) a h Z}
    (z : shift Z l m (a+h+1) j f ∈ supported φ B c (l-j) (m-j)) :
    f ∈ supported φ B c (l-(j+1)) (m-(j+1)) := by
  intro p q r e g b
  have eq := z p q r e g b
  rw [value_shift] at eq
  exact (mul_eq_zero.mp eq).resolve_left (sep_nodes φ p q)

variable {f : SideA a h (j+1) → Z}
theorem shift_localA (z : shift Z (a+1) h (a+h+1) j f ∈ localA φ B j c) : f ∈ localA φ B (j+1) c := by
  refine ⟨support_shift φ z.1,recoverA φ (by omega) ?_⟩
  intro p q
  have e := vanA φ z.2 p q
  rw [value_shift] at e
  exact (mul_eq_zero.mp e).resolve_left (sep_nodes φ p q)

theorem shift_localB {g : SideB a h (j+1) → Z}
    (z : shift Z a (h+1) (a+h+1) j g ∈ localB φ B j c) : g ∈ localB φ B (j+1) c := by
  refine ⟨support_shift φ z.1,recoverB φ (by omega) ?_⟩
  intro p q
  have e := vanB φ z.2 p q
  rw [value_shift] at e
  exact (mul_eq_zero.mp e).resolve_left (sep_nodes φ p q)

end
end Harborth.OddGrid.Mixed
end

/-! ### Trace -/
section
namespace Harborth.OddGrid.Mixed
open Finset Module LinearMap
noncomputable section
variable {l m k j : ℕ} {Z : Type} [Field Z]
abbrev Trace (k j : ℕ) := Fin (k-1-2*j) × Fin k
abbrev Block (l m k j : ℕ) := Box (l-j) (m-j) k
def collapse (e : l+m=k) (i : Block l m k j) : Trace k j :=
  (⟨i.1.val+i.2.1.val,by omega⟩,i.2.2)

def traceMap (Z : Type) [Field Z] (j : ℕ) (e : l+m=k) : (Block l m k j → Z) →ₗ[Z] (Trace k j → Z) where
  toFun f := ∑ i, Pi.single (collapse e i) (f i)
  map_add' := by intros; simp [Pi.single_add,sum_add_distrib]
  map_smul' := by intros; funext z; simp [Finset.sum_apply,Pi.single_apply,mul_sum,mul_ite]

variable (e : l+m=k)
theorem trace_single (i : Block l m k j) (x : Z) :
    traceMap Z j e (Pi.single i x) = Pi.single (collapse e i) x := by
  change ∑ r : Block l m k j, (Pi.single (collapse e r) ((Pi.single i x : (Block l m k j → Z)) r) : Trace k j → Z) = _
  rw [sum_eq_single i]
  · simp
  · intro r _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem trace_surj (hj : j < min l m) : Function.Surjective (traceMap Z j e) := by
  have hc : Function.Surjective (collapse (j:=j) e) := by
    rintro ⟨t,r⟩
    refine ⟨(⟨min t.val (l-j-1),by omega⟩,⟨t.val-(l-j-1),by omega⟩,r),?_⟩
    apply Prod.ext
    · apply Fin.ext
      simp only [collapse]
      omega
    · rfl
  choose v hv using hc
  intro g
  refine ⟨∑ r, Pi.single (v r) (g r),?_⟩
  simp only [map_sum,trace_single,hv]
  funext r
  simp [Finset.sum_apply,Pi.single_apply]

variable [CharP Z 2]
theorem trace_shift (f : (Block l m k (j+1) → Z)) : traceMap Z j e (shift Z l m k j f) = 0 := by
  change traceMap Z j e (∑ i, (Pi.single (raiseX i) (f i) + Pi.single (raiseY i) (f i))) = _
  simp only [map_sum,map_add,trace_single]
  refine sum_eq_zero fun i _ => ?_
  have eq : collapse e (raiseX i) = collapse e (raiseY i) := by
    apply Prod.ext
    · apply Fin.ext
      simp only [collapse,raiseX,raiseY]
      omega
    · rfl
  rw [eq]
  funext r
  rw [Pi.add_apply,CharTwo.add_self_eq_zero,Pi.zero_apply]

theorem division (hi : Function.Injective (shift Z l m k j)) :
    LinearMap.ker (traceMap Z j e) = LinearMap.range (shift Z l m k j) := by
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨f,rfl⟩
    exact trace_shift e f
  · rw [finrank_range_of_inj hi]
    by_cases hj : j < min l m
    · have t := (traceMap Z j e).finrank_range_add_finrank_ker
      rw [range_eq_top.mpr (trace_surj e hj),finrank_top] at t
      have u : Fintype.card (Trace k j) + Fintype.card (Block l m k (j+1)) =
          Fintype.card (Block l m k j) := by
        simp only [Trace,Block,Box,Fintype.card_prod,Fintype.card_fin]
        rw [show l-j = (l-(j+1))+1 by omega,show m-j = (m-(j+1))+1 by omega,
          show k-1-2*j=(l-(j+1))+(m-(j+1))+1 by omega]
        ring
      rw [finrank_pi,finrank_pi,← u] at t
      rw [finrank_pi]
      exact le_of_eq (Nat.add_left_cancel t)
    have empty : IsEmpty (Block l m k j) := ⟨fun p => by
      have h₁ := p.1.isLt
      have h₂ := p.2.1.isLt
      omega⟩
    rw [finrank_zero_of_subsingleton]
    exact Nat.zero_le _

end
end Harborth.OddGrid.Mixed
end
