import Harborth.OneGrid.Systems.Mask
import Harborth.OddGrid.TransferDivide
import Harborth.OddGrid.First

/-!
# Injectivity for an odd grid: Swap
Paper: Section `sec:odd`, Proposition `prop:inj`.
Parts: TransferProduct, SwapBase, Swap, SwapStart, TransferAssemble. Last result: `transfer`.
-/

/-! ### TransferProduct -/
section
namespace Harborth.OddGrid.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

open Index Finset
variable {G : B1 a b 1} {S : System a b}

def L (u w : ℕ) : Poly a b := mono (2*u) (2*w) 0 0
def W (S : System a b) (n : ℕ) := X 1 * S.A.r n + X 3 * S.B.r n
def d (S : System a b) (n : ℕ) := X 1 * S.A.e n + X 3 * S.B.e n
def F (G : B1 a b 1) (S : System a b) (n : ℕ) (f : Poly a b) := M G (xi * S.r n * f)
def sq (G : B1 a b 1) (S : System a b) (i u w : ℕ) :=
  M G (xi * L u w * (X 1 * (S.A.r i)^2 + X 3 * (S.B.r i)^2))

def MaskGoal : Prop := ∀ {a b}, 2 ≤ a → 2 ≤ b → ∀ (G : B1 a b 1) (S : System a b),
  Prepared G S → First.DoneX G S → ∀ i u w : ℕ, 2 ≤ i → u < i → 0 < w → w < i →
  F G S 0 (L u w * W S (2*i)) =
    F G S (2*i) (L u w * rev (W S 0)) + F G S 0 (rev (L u w) * rev (W S (2*i)))

def DirectGoal : Prop := ∀ {a b}, 2 ≤ a → 2 ≤ b → ∀ (G : B1 a b 1) (S : System a b),
  Prepared G S → First.DoneX G S → ∀ i u w : ℕ, 2 ≤ i → u < i → 0 < w → w < i →
  F G S 0 (L u w * W S (2*i)) =
    sq G S i u w + ∑ l ∈ range (2*i), F G S (l+1) (L u w * d S (2*i-(l+1)))

def peak (G : B1 a b 1) (S : System a b) (i u w : ℕ) (f : Poly a b) :=
  F G S 0 (onMono (a:=a) (b:=b) (fun x y s t =>
    if u+1=i ∧ x+2*i=a ∧ s+1=a then
      mono (a-2) (y+t+2*w+1-b) (a-1) (min (y+t+2*w+1) b)
    else 0) f)

def SumGoal : Prop := ∀ {a b}, 2 ≤ a → 2 ≤ b → ∀ (G : B1 a b 1) (S : System a b),
  Prepared G S → First.DoneX G S → ∀ i u w : ℕ, 2 ≤ i → u < i → 0 < w → w < i →
  (∀ q, high a b i u w q → phi G S q = 0) →
  ∑ l ∈ range (2*i), F G S (l+1) (L u w * d S (2*i-(l+1))) =
    peak G S i u w (S.r (2*i))

def ReflectedGoal : Prop := ∀ {a b}, 2 ≤ a → 2 ≤ b → ∀ (G : B1 a b 1) (S : System a b),
  Prepared G S → First.DoneX G S → ∀ i u w : ℕ, 2 ≤ i → u < i → 0 < w → w < i →
  (∀ q, high a b i u w q → phi G S q = 0) →
  F G S (2*i) (L u w * rev (W S 0)) + F G S 0 (rev (L u w) * rev (W S (2*i))) =
    peak G S i u w (S.r (2*i))

end
end Harborth.OddGrid.Slot.Transfer
end

/-! ### SwapBase -/
section
namespace Harborth.OddGrid.Slot.Swap
open Harborth.Chains Harborth.Cycles Harborth.Chains.Pencil
open Harborth.Common (F weight)
open MvPolynomial Finset
noncomputable section
variable {a b l m n : ℕ}
set_option maxHeartbeats 1200000

def edge : Edge l m n ≃ Edge m l n where
  toFun := Sum.elim (fun p => .inl p.swap)
    (Sum.elim (fun p => .inr (.inr p.swap)) (fun p => .inr (.inl p.swap)))
  invFun := Sum.elim (fun p => .inl p.swap)
    (Sum.elim (fun p => .inr (.inr p.swap)) (fun p => .inr (.inl p.swap)))
  left_inv := by rintro (p|p|p) <;> rfl
  right_inv := by rintro (p|p|p) <;> rfl

theorem sep (e d : Edge l m n) : Independent (edge e) (edge d) ↔ Independent e d := by
  rcases e with p|p|p <;> rcases d with q|q|q <;>
    simp [Independent,ends,edge,and_comm]

theorem cyc (z : Edge l m n → F) (h : cycle PL.first PL.lastV z) :
    cycle PL.first PL.lastV (fun e : Edge m l n => z (edge e)) := by
  intro v
  rw [← (edge : Edge l m n ≃ Edge m l n).sum_comp,← (edge : Edge l m n ≃ Edge m l n).sum_comp
    (fun e => if PL.lastV e = v then z (edge e) else 0),add_comm]
  rcases v with i|j|k
  · simpa [Fintype.sum_sum_type,PL.first,PL.lastV,ends,edge] using h (.inr (.inl i))
  · simpa [Fintype.sum_sum_type,PL.first,PL.lastV,ends,edge] using h (.inl j)
  · simpa [Fintype.sum_sum_type,PL.first,PL.lastV,ends,edge] using h (.inr (.inr k))

def graph (G : B1 a b 1) : B1 b a 1 where
  bit e d := G.bit (edge e) (edge d)
  diag e := G.diag _
  adj e d ne ns := G.adj _ _ (edge.injective.ne ne) (mt (sep e d).mp ns)
  disjoint e d s := G.disjoint _ _ ((sep e d).mpr s)
  products x y hx hy := by
    have h := G.products _ _ (cyc x hx) (cyc y hy)
    rw [← (edge : Edge (2*b+1) (2*a+1) 1 ≃ _).sum_comp] at h
    refine Eq.trans ?_ h
    apply sum_congr rfl
    intro e _
    rw [← (edge : Edge (2*b+1) (2*a+1) 1 ≃ _).sum_comp
      (fun d => x (edge (edge e)) * y (edge d) * ZMod.castHom (dvd_refl 2) F (G.bit (edge e) d))]
    have inv (d : Edge (2*b+1) (2*a+1) 1) : edge (edge d) = d := by rcases d with p|p|p <;> rfl
    simp only [inv]

def scalar : K a b ≃+* K b a :=
  IsFractionRing.ringEquivOfRingEquiv
    (renameEquiv F (Equiv.sumCongr (Equiv.sumComm (O a) (O b)) (Equiv.sumComm (O a) (O b)))).toRingEquiv

theorem sx (p : O a) : scalar (x (h:=b) p) = y p := by
  rw [x,node,scalar,IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    AlgEquiv.coe_ringEquiv,renameEquiv_apply,rename_X]
  rfl

theorem sy (q : O b) : scalar (y (a:=a) q) = x q := by
  rw [y,node,scalar,IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    AlgEquiv.coe_ringEquiv,renameEquiv_apply,rename_X]
  rfl

def perm : Fin 4 ≃ Fin 4 :=
  ⟨![1,0,3,2],![1,0,3,2],by intro i;fin_cases i <;> rfl,by intro i;fin_cases i <;> rfl⟩

def poly : Poly a b ≃+* Poly b a :=
  (mapEquiv (Fin 4) scalar).trans (renameEquiv (K b a) perm).toRingEquiv

theorem poly_X (i : Fin 4) : poly (X i : Poly a b) = X (perm i) := by
  simp [poly]

theorem poly_smul (c : K a b) (f : Poly a b) : poly (c • f) = scalar c • poly f := by
  simp [poly,smul_eq_C_mul]

theorem poly_mono (i j s t : ℕ) : poly (mono i j s t : Poly a b) = mono j i t s := by
  simp only [mono,map_mul,map_pow,poly_X]
  change (X 1 : Poly b a) ^ i * X 0 ^ j * X 3 ^ s * X 2 ^ t = _
  ac_rfl

theorem poly_xi : poly (xi : Poly a b) = eta := by rw [xi,map_add,poly_X,poly_X];rfl
theorem poly_eta : poly (eta : Poly a b) = xi := by rw [eta,map_add,poly_X,poly_X];rfl
theorem poly_wz : poly (wz : Poly a b) = wz := by
  change poly (xi * eta : Poly a b) = xi * eta
  rw [map_mul,poly_xi,poly_eta,mul_comm]

theorem poly_rev (f : Poly a b) : poly (rev f) = rev (poly f) := by
  induction f using Transfer.by_mono with
  | h => rw [rev_mono,poly_mono,poly_mono,rev_mono]
  | z => simp [rev]
  | add _ _ i j => simp only [rev,map_add] at *; rw [i,j]
  | scale _ _ i => simp only [rev,map_smul,poly_smul] at *; rw [i]

theorem eval_poly (p q : Grid a b) (f : Poly a b) :
    atPair p.swap q.swap (poly f) = scalar (atPair p q f) := by
  induction f using Transfer.by_mono with
  | h => simp only [poly_mono,at_mono,map_mul,map_pow,sx,sy,Prod.fst_swap,Prod.snd_swap];ac_rfl
  | z => simp
  | add _ _ i j => simp only [map_add,i,j]
  | scale _ _ i => simp only [poly_smul,map_smul,smul_eq_mul,map_mul,i]

theorem wt_swap (p : Grid a b) : wt p.swap = scalar (wt p) := by
  simp [wt,Common.weight,map_prod,sx,sy,mul_comm]

theorem fold_poly (C : Kernel a b) (D : Kernel b a)
    (h : ∀ p q, D p.swap q.swap = scalar (C p q)) (f : Poly a b) :
    fold D (poly f) = scalar (fold C f) := by
  rw [fold_apply,fold_apply,map_sum,← (Equiv.prodComm (O a) (O b)).sum_comp]
  apply sum_congr rfl
  intro p _
  rw [map_sum,← (Equiv.prodComm (O a) (O b)).sum_comp]
  apply sum_congr rfl
  intro q _
  change wt p.swap * wt q.swap * D p.swap q.swap * atPair p.swap q.swap (poly f) = _
  rw [wt_swap,wt_swap,h,eval_poly]
  simp only [map_mul]

theorem bit (z : F) : scalar (algebraMap F (K a b) z) = algebraMap F (K b a) z := by
  rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide) z with rfl|rfl <;> simp

variable (G : B1 a b 1)

theorem M_poly (f : Poly a b) : M (graph G) (poly f) = scalar (M G f) := by
  apply fold_poly
  intro p q
  rw [spoke,spoke,map_add,add_comm]
  unfold Mixed.entry
  rw [bit,bit]
  rfl

theorem rect_swap (p q : Grid a b) : rect (graph G) p.swap q.swap = scalar (rect G p q) := by
  unfold rect Mixed.entry
  rw [bit]
  rfl

theorem col_poly (f : Poly a b) : fold (col (graph G)) (poly f) = scalar (fold (row G) f) := by
  apply fold_poly
  intro p q
  simp only [col,row,Prod.fst_swap,Prod.snd_swap,rect_swap,apply_ite scalar,map_zero]

theorem row_poly (f : Poly a b) : fold (row (graph G)) (poly f) = scalar (fold (col G) f) := by
  apply fold_poly
  intro p q
  simp only [col,row,Prod.fst_swap,Prod.snd_swap,rect_swap,apply_ite scalar,map_zero]

theorem all_vanish (f : Poly a b) (hf : ordered G f = 0)
    (p q : Grid a b) (hp : p.1 ≠ q.1) (hq : p.2 ≠ q.2)
    (h : G.bit (.inl p) (.inl q) = 1) : atPair p q f = 0 := by
  rcases lt_or_gt_of_ne hp with l|l
  · let z : ↥(crossings G) := ⟨(p,q),mem_filter.mpr ⟨mem_univ _,l,hq,h⟩⟩
    exact congrFun (congrArg Prod.fst hf) z
  rw [symm_bit G p q hp hq] at h
  let z : ↥(crossings G) := ⟨(q,p),mem_filter.mpr ⟨mem_univ _,l,hq.symm,h⟩⟩
  exact congrFun (congrArg Prod.snd hf) z

theorem vanish (f : Poly a b) (hf : ordered G f = 0) :
    ordered (graph G) (poly f) = 0 := by
  have zero (p q : Grid b a) (hp : p.1 ≠ q.1) (hq : p.2 ≠ q.2)
      (h : (graph G).bit (.inl p) (.inl q) = 1) : atPair p q (poly f) = 0 := by
    change atPair p.swap.swap q.swap.swap (poly f) = 0
    rw [eval_poly,all_vanish G f hf _ _ hq hp h,map_zero]
  apply Prod.ext
  · funext z
    obtain ⟨l,n,h⟩ := (mem_filter.mp z.property).2
    exact zero _ _ l.ne n h
  · funext z
    obtain ⟨l,n,h⟩ := (mem_filter.mp z.property).2
    rw [symm_bit (graph G) _ _ l.ne n] at h
    exact zero _ _ l.ne.symm n.symm h

end
end Harborth.OddGrid.Slot.Swap
end

/-! ### Swap -/
section
namespace Harborth.OddGrid.Slot
noncomputable section
variable {a b : ℕ}
namespace Swap
set_option maxHeartbeats 900000

theorem span_poly {P Q : Pred} {f : Poly a b} (hf : f ∈ span a b P)
    (h : ∀ i j s t, P i j s t → Q j i t s) : poly f ∈ span b a Q := by
  induction hf using Submodule.span_induction with
  | mem f m =>
    obtain ⟨i,j,s,t,p,rfl⟩ := m
    rw [poly_mono]
    exact mono_mem (h _ _ _ _ p)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ i j => rw [map_add];exact Submodule.add_mem _ i j
  | smul c _ _ i => rw [poly_smul];exact Submodule.smul_mem _ _ i

variable {G : B1 a b 1} {S : System a b}

theorem van_test {P Q : Pred} {f : Poly a b}
    (h : ∀ E ∈ span a b P, M G (wz * f * E) = 0)
    (hp : ∀ i j s t, Q i j s t → P j i t s) :
    ∀ E ∈ span b a Q, M (graph G) (wz * poly f * E) = 0 := by
  intro E he
  apply Transfer.span_test he
  intro i j s t q
  have e := congrArg scalar (h (mono j i t s) (mono_mem (hp _ _ _ _ q)))
  rw [← M_poly,map_mul poly,map_mul poly,poly_wz,poly_mono,map_zero] at e
  exact e

def tail (T : Tail a b) : Tail b a where
  e i := poly (T.e i)
  r i := poly (T.r i)
  recurs i := by
    have pv : poly (v : Poly a b) = v := by
      rw [v,map_mul poly,poly_X,poly_X,mul_comm];rfl
    rw [T.recurs i,map_add,map_mul poly,pv]
  finite := by
    obtain ⟨n,h⟩ := T.finite
    exact ⟨n,fun i hi => by rw [h i hi,map_zero]⟩

theorem lift (h : Lift G S) : Lift (graph G) ⟨tail S.B,tail S.A⟩ := by
  refine ⟨fun i => span_poly (h.dimB i) (fun _ _ _ _ p => p),
    fun i => span_poly (h.dimA i) (fun _ _ _ _ p => p),
    fun i => van_test (h.vanB i) (fun _ _ _ _ p => p),
    fun i => van_test (h.vanA i) (fun _ _ _ _ p => p),?_,?_⟩
  · intro i g k u v
    have e := congrArg scalar (h.mixB i g k u v)
    rw [← M_poly,map_mul poly,map_mul poly,map_mul poly,poly_wz,poly_mono,map_zero] at e
    exact e
  · intro i g k u v
    have e := congrArg scalar (h.mixA i g k u v)
    rw [← M_poly,map_mul poly,map_mul poly,map_mul poly,poly_wz,poly_mono,map_zero] at e
    exact e

theorem central (h : Central G S) : Central (graph G) ⟨tail S.A,tail S.B⟩ := by
  refine ⟨fun i => span_poly (h.dimA i) (by intros;omega),?_,
    fun i => van_test (h.vanA i) (by intros;omega)⟩
  intro i
  change poly (S.B.e i) = 0
  rw [h.dimB,map_zero]

theorem prepared (h : Prepared G S) :
    ∃ T : System b a, Prepared (graph G) T ∧ (∀ i, T.r i = poly (S.r i)) ∧ T.J = poly S.J := by
  obtain ⟨T,kind,r⟩ : ∃ T : System b a,
      (Lift (graph G) T ∨ Central (graph G) T) ∧ ∀ i, T.r i = poly (S.r i) := by
    rcases h.kind with l|c
    · refine ⟨_,Or.inl (lift l),fun i => ?_⟩
      rw [System.r,System.r,map_add,add_comm];rfl
    refine ⟨_,Or.inr (central c),fun i => ?_⟩
    rw [System.r,System.r,map_add];rfl
  have j : T.J = poly S.J := by rw [System.J,System.J,r,map_add,poly_rev]
  refine ⟨T,⟨kind,by rw [j];exact vanish G _ h.vanish,?_,?_⟩,r,j⟩
  · intro e he g hg k hk i hi
    have eq := congrArg scalar (h.startY e he g hg k hk i hi)
    rw [← col_poly,← M_poly,map_mul poly,map_mul poly,map_add,poly_mono,poly_mono,poly_mono] at eq
    rw [j,r]
    exact eq
  · intro e he g hg k hk i hi
    have eq := congrArg scalar (h.startX e he g hg k hk i hi)
    rw [← row_poly,← M_poly,map_mul poly,map_mul poly,map_add,poly_mono,poly_mono,poly_mono] at eq
    rw [j,r]
    exact eq

end Swap

namespace Transfer
open Swap

theorem swap (h : ∀ {a b}, 2 ≤ a → 2 ≤ b → ∀ (G : B1 a b 1) (S : System a b),
    Prepared G S → eta ∣ S.J ∧ PositiveX G S) :
    ∀ {a b}, 2 ≤ a → 2 ≤ b → ∀ (G : B1 a b 1) (S : System a b),
    Prepared G S → xi ∣ S.J ∧ PositiveY G S := by
  intro a b ha hb G S p
  obtain ⟨T,q,r,j⟩ := prepared p
  obtain ⟨d,x⟩ := h hb ha (graph G) T q
  constructor
  · obtain ⟨f,hf⟩ := d
    obtain ⟨g,rfl⟩ := (poly (a:=a) (b:=b)).surjective f
    refine ⟨g,poly.injective ?_⟩
    rw [map_mul poly,poly_xi,← j,hf]
  intro i u v s t k
  apply (Swap.scalar (a:=a) (b:=b)).injective
  rw [← M_poly,map_mul poly,map_mul poly,poly_eta,poly_mono,← r,map_zero]
  exact x i v u t s k

end Transfer
end
end Harborth.OddGrid.Slot
end

/-! ### SwapStart -/
section
namespace Harborth.OddGrid.Slot.Swap
open MvPolynomial
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b} {T : System b a}

theorem poly_diag (f : Poly a b) : poly (diag f) = diag (poly f) := by
  induction f using Transfer.by_mono with
  | h i j s t =>
    rw [poly_mono]
    simp only [diag,mono,map_mul,map_pow,rename_X,poly_X]
    simp [perm]
    ac_rfl
  | z => simp [diag]
  | add _ _ i j => simp only [diag,map_add] at *; rw [i,j]
  | scale _ _ i => simp only [diag,map_smul,poly_smul] at *; rw [i]

theorem startY (h : T.r 0 = poly (S.r 0)) (e : StartX (graph G) T) : StartY G S := by
  have j : T.J = poly S.J := by rw [System.J,System.J,h,map_add,poly_rev]
  intro u hu g hg k hk i hi
  apply (scalar (a:=a) (b:=b)).injective
  rw [← col_poly,← M_poly,map_mul poly,map_mul poly,map_add,poly_mono,poly_mono,poly_mono,← j,← h]
  exact e u hu g hg k hk i hi

end
end Harborth.OddGrid.Slot.Swap
end

/-! ### TransferAssemble -/
section
namespace Harborth.OddGrid.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

open First
theorem square_of_products (mask : MaskGoal) (direct : DirectGoal) (sum : SumGoal)
    (reflected : ReflectedGoal) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (G : B1 a b 1) (S : System a b) (p : Prepared G S) (h : DoneX G S) : OddGrid.Slot.Transfer.Square G S := by
  intro i u w hi hu hw hw' kill g hg y hy t ht
  have eq := direct ha hb G S p h i u w hi hu hw hw'
  rw [mask ha hb G S p h i u w hi hu hw hw',
    sum ha hb G S p h i u w hi hu hw hw' kill,
    reflected ha hb G S p h i u w hi hu hw hw' kill] at eq
  have z : sq G S i u w = 0 := add_right_cancel (eq.symm.trans (zero_add _).symm)
  have r : M G (xi * (mono 0 1 0 0 * (mono u w 0 0 * S.A.r i)^2 +
      mono 0 0 0 1 * (mono u w 0 0 * S.B.r i)^2)) = 0 := by
    unfold sq at z
    convert z using 2
    simp [mono,L,pow_mul]; ring
  have k := derivative_zero r (basic_B p.kind hu.le hw'.le) a le_rfl g hg.le t ht y hy
  rw [System.r,mul_add]
  exact k

theorem transfer (first : First.Goal) (mask : MaskGoal) (direct : DirectGoal)
    (sum : SumGoal) (reflected : ReflectedGoal) : TransferGoal := by
  have half : ∀ {a b}, 2 ≤ a → 2 ≤ b → ∀ (G : B1 a b 1) (S : System a b),
      Prepared G S → eta ∣ S.J ∧ PositiveX G S := by
    intro a b ha hb G S p
    have h := first ha hb G S p
    exact ⟨h.1,positive hb p.kind h (square_of_products mask direct sum reflected ha hb G S p h)⟩
  intro a b ha hb G S p
  obtain ⟨hy,x⟩ := half ha hb G S p
  obtain ⟨hx,y⟩ := swap half ha hb G S p
  exact division ha hb p.kind hx hy x y

end
end Harborth.OddGrid.Slot.Transfer
end
