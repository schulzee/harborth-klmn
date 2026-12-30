import Harborth.OneGrid.EvenSpace.Point
import Harborth.OneGrid.EvenSpace.Free
import Harborth.OneGrid.EvenSpace.Divide
import Harborth.Count.Even.Samples

/-!
# One grid: the first space for an even grid: Move
Paper: Section `sec:W1`, Proposition `prop:W1`.
Parts: Count, Join, Zero, Tail, Move, Edge, Residual, Numerator. Last result: `num_eq`.
-/

/-! ### Count -/
section
namespace Harborth.EvenGrid.Grid
open Common Common.Ordered Common.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

open Module LinearMap Harborth.Detectors
set_option maxHeartbeats 500000

/-- Sections 6 and 7. Injectivity is needed only for elements with zero diagonal. -/
structure Witness (D : B1 a d) where
  S : Submodule (K a d) (Slot a d)
  caps : S ≤ spanOf (support a d)
  size : a*(a-1)*d*(d-1) + finrank (K a d) (spaceA D 0) +
    ∑ j ∈ Icc 1 (min a d-1), sigma D j ≤ finrank (K a d) S
  tests : ∀ J ∈ S, ∀ L ∈ S, target D (wz a d * J * rev L) = 0
  unique : ∀ J ∈ S, Vanish D J → (∀ i p, J i p i p = 0) → J = 0

theorem dim (w : Witness D) : finrank (K a d) w.S ≤ gridCount D := by
  let e := (ordered D).comp w.S.subtype
  have inj : Function.Injective e := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro J h
    have hv := vanishes (D:=D) (J:=J.val) h
    exact Subtype.ext (w.unique J.val J.property hv (diagonal (w.caps J.property) hv
      (w.tests _ J.property _ J.property)))
  have h := finrank_isotropic_le (pairing D) (nondegenerate D) (range e) (by
    rintro _ ⟨J,rfl⟩ _ ⟨L,rfl⟩
    exact zero_pair (w.caps J.property) (w.caps L.property)
      (w.tests _ J.property _ L.property) (w.tests _ L.property _ J.property))
  rw [finrank_range_of_inj inj,finrank_prod,finrank_pi,Fintype.card_coe,← two_mul] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

theorem grid (ha : 2 ≤ a) (hd : 2 ≤ d) (w : Witness D) :
    (twiceSigma D:ℤ) ≤ 2*excess D := by
  have h := w.size.trans (dim w)
  unfold twiceSigma excess
  rw [show sigma D 0 = 2 * finrank (K a d) (spaceA D 0) by
    unfold sigma; rw [← level_zero D (by omega),two_mul]]
  zify [show 1 ≤ a by omega, show 1 ≤ d by omega] at h
  push_cast
  linarith only [h]

theorem exact_grid (f : ∀ {a d}, 2 ≤ a → 2 ≤ d → ∀ D : B1 a d, Nonempty (Witness D)) :
    ExactGrid := by
  intro a d ha hd D
  exact grid ha hd (Classical.choice (f ha hd D))

end
end Harborth.EvenGrid.Grid
end

/-! ### Join -/
section
namespace Harborth.EvenGrid.Grid
open Common Common.Ordered Common.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

open Special Module LinearMap
set_option maxHeartbeats 800000
abbrev Tails (D : B1 a d) := (c : Level a d) → ↥(limA D c.val) × ↥(limB D c.val)

theorem tails_dim (D : B1 a d) (ha : 0 < a) (hd : 0 < d) :
    ∑ j ∈ Icc 1 (min a d - 1), sigma D j ≤ finrank (K a d) (Tails D) := by
  unfold Tails
  rw [Module.finrank_pi_fintype,← sum_attach]
  apply sum_le_sum
  intro j _
  rw [finrank_prod]
  exact sized D ha hd j.val

theorem center_dim (ha : 0 < a) (hd : 0 < d) (t : LevelZero D (limA D 0)) :
    a*(a-1)*d*(d-1) + finrank (K a d) (spaceA D 0) ≤ finrank (K a d) (center D) := by
  have e : middleA D ≤ ASpace a d := inf_le_left
  have f : middleB D ≤ BSpace a d := inf_le_left
  rw [center,center_size e f,add_assoc]
  exact Nat.add_le_add_left ((sizeA D ha hd 0).trans t.bound) _

structure Lifts (D : B1 a d) where
  level : LevelZero D (limA D 0)
  lift : Tails D →ₗ[K a d] Slot a d
  recover : ∀ x, lift x ∈ center D → x = 0
  caps : range lift ≤ spanOf (support a d)
  tests : ∀ J ∈ center D ⊔ range lift, ∀ L ∈ center D ⊔ range lift, form D J L = 0
  unique : ∀ J ∈ center D ⊔ range lift, Vanish D J → (∀ i p, J i p i p = 0) → J = 0

theorem Lifts.dim (ha : 0 < a) (hd : 0 < d) (t : Lifts D) :
    a*(a-1)*d*(d-1) + finrank (K a d) (spaceA D 0) +
      ∑ j ∈ Icc 1 (min a d-1), sigma D j ≤ finrank (K a d) (center D ⊔ range t.lift : Space a d) := by
  have inj : Function.Injective t.lift := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact t.recover x (hx.symm ▸ (center D).zero_mem)
  have ds : Disjoint (center D) (range t.lift) := by
    apply Submodule.disjoint_def.mpr
    rintro _ h ⟨x,rfl⟩
    rw [t.recover x h,map_zero]
  have e := Submodule.finrank_sup_add_finrank_inf_eq (center D) (range t.lift)
  rw [ds.eq_bot,finrank_bot,add_zero,finrank_range_of_inj inj] at e
  rw [e]
  exact Nat.add_le_add (center_dim ha hd t.level) (tails_dim D ha hd)

theorem of_lifts (f : ∀ {a d}, 2 ≤ a → 2 ≤ d → ∀ D : B1 a d, Nonempty (Lifts D)) :
    ExactGrid := by
  apply exact_grid
  intro a d ha hd D
  obtain ⟨t⟩ := f ha hd D
  exact ⟨⟨_,sup_le (center_support _) t.caps,t.dim (by omega) (by omega),t.tests,t.unique⟩⟩

end
end Harborth.EvenGrid.Grid
end

/-! ### Zero -/
section
namespace Harborth.EvenGrid.Special
open Common Finset Matrix Module LinearMap Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift
open Harborth.OddGrid.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

open Harborth.EvenGrid.Grid
def projections (D : B1 a d) (ha : 0 < a) (hd : 0 < d) (j : ℕ) : LevelZero D (EvenGrid.Special.limA D j) where
  X := (X a d j).domRestrict _
  Y := ((Y a d j).codRestrict (GSpace a d) Y_box).domRestrict _
  sep x hx hy := Subtype.ext (read_pair x.property hx (congrArg Subtype.val hy))
  box x := X_box x.val hd
  low x := low_box x.property hd
  high x := high_box x.property ha

end
end Harborth.EvenGrid.Special
end

/-! ### Tail -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
def atOrder (P : Coeff a d j) (m : ℕ) : Small a d j := fun i => (P i).coeff m
def shifted (i : Box a d j) (l : ℕ) : Powers :=
  ⟨i.2.1.val,i.1.val+l,d-1-(i.2.2.val-a)+l,a-1⟩

def part (P : Coeff a d j) (m : ℕ) (i : Box a d j) : Slot a d :=
  ∑ l ∈ range (m+1), if a+l < i.2.2.val then (P i).coeff (m-l) • mono (shifted i l) else 0

def edgePart (P : Coeff a d j) (m : ℕ) (i : Box a d j) : Slot a d :=
  if a < i.2.2.val ∧ i.2.2.val-a ≤ m then
    (P i).coeff (m-(i.2.2.val-a)) • mono ⟨i.2.1.val,i.1.val+(i.2.2.val-a),0,a⟩ else 0

def second (P : Coeff a d j) (m : ℕ) := ∑ i, part P m i
def edge (P : Coeff a d j) (m : ℕ) := ∑ i, edgePart P m i

def xp (a d : ℕ) : Slot a d := fun _ p _ _ => s p
def sr (a d : ℕ) : Slot a d := fun _ _ _ r => s r

def shiftBox (a d j m : ℕ) (e : Powers) :=
  e.s+j < a+m ∧ e.u+j < d ∧ e.y+1 = a ∧ e.v+2 ≤ d

theorem second_mem (P : Coeff a d j) (m : ℕ) :
    second P m ∈ spanOf (shiftBox a d j m) := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro l hl
  split
  · apply Submodule.smul_mem
    apply mon_mem
    have := mem_range.mp hl
    have ha := i.1.isLt
    simp only [shiftBox,shifted]
    omega
  exact Submodule.zero_mem _

theorem second_zero (P : Coeff a d j) : second P 0 = Y a d j (atOrder P 0) := by
  rw [second,Y,LinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  simp [part,shifted,atOrder,yp]
  split
  · rw [show d-1-(i.2.2.val-a) = a+d-1-i.2.2.val by omega]
  rfl

theorem edge_zero (P : Coeff a d j) : edge P 0 = 0 := by
  apply sum_eq_zero
  intro i _
  rw [edgePart,if_neg (by omega)]

end
end Harborth.EvenGrid.Positive
end

/-! ### Move -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path

def nextPart (P : Coeff a d j) (m : ℕ) (i : Box a d j) : Slot a d :=
  ∑ l ∈ range (m+1), if a+(l+1) < i.2.2.val then
    (P i).coeff (m-l) • mono (shifted i (l+1)) else 0

theorem advance (P : Coeff a d j) (m : ℕ) :
    second P (m+1) = (∑ i, nextPart P m i) + Y a d j (atOrder P (m+1)) := by
  rw [second,Y,LinearMap.sum_apply,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [part,sum_range_succ']
  simp [nextPart,shifted,atOrder,yp]
  split
  · rw [show d-1-(i.2.2.val-a) = a+d-1-i.2.2.val by omega]
  rfl

theorem edge_sum (P : Coeff a d j) (m : ℕ) (i : Box a d j) :
    edgePart P (m+1) i =
      ∑ l ∈ range (m+1), if i.2.2.val = a+(l+1) then
        (P i).coeff (m-l) • mono ⟨i.2.1.val,i.1.val+(l+1),0,a⟩ else 0 := by
  unfold edgePart
  split
  · rw [sum_eq_single_of_mem (i.2.2.val-a-1) (mem_range.mpr (by omega))]
    · rw [if_pos (by omega),show i.2.2.val-a-1+1=i.2.2.val-a by omega,
        show m-(i.2.2.val-a-1)=m+1-(i.2.2.val-a) by omega]
    intro l _ ne
    rw [if_neg (by omega)]
  symm
  apply sum_eq_zero
  intro l hl
  rw [if_neg (by have := mem_range.mp hl; omega)]

theorem move (P : Coeff a d j) (m : ℕ) :
    V a d * (xp a d * second P m) =
      sr a d * (∑ i, nextPart P m i) + powT a d * edge P (m+1) := by
  simp only [second,edge,edge_sum,part,nextPart,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro l _
  have ha := i.1.isLt
  rcases lt_trichotomy (i.2.2.val) (a+(l+1)) with g|g|g
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    simp
  · rw [if_pos (by omega),if_neg (by omega),if_pos g,mul_zero,zero_add]
    funext q p t r
    simp only [xp,V,powT,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mono,shifted]
    rw [show d-1-(i.2.2.val-a)+l=d-1-1 by omega,
      show u (a:=a) t ^ (d-1) = u t ^ (d-1-1) * u t by rw [← pow_succ];congr 1;omega,
      show s (d:=d) r ^ a = s r ^ (a-1)*s r by rw [← pow_succ];congr 1;omega]
    simp only [pow_add,pow_one,pow_zero]
    ring
  rw [if_pos (by omega),if_pos g,if_neg (by omega),mul_zero,add_zero]
  funext q p t r
  simp only [xp,sr,V,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mono,shifted,pow_add,pow_one]
  ring

end
end Harborth.EvenGrid.Positive
end

/-! ### Edge -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Polynomial
def last (P : Coeff a d j) (p : A a) (q : A d) :=
  ∑ i, C (s p ^ i.1.val * u q ^ i.2.1.val * s p ^ i.2.2.val) *
    P i * Polynomial.X ^ (i.2.2.val-a)

variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

theorem last_zero (hf : f ∈ specA D j) (hn : Normalized f P)
    (p : A a) (q : A d) : last P p q = 0 := by
  apply inc_inj
  rw [map_zero,← vanish hf.1 p q,last,Special.value,map_sum]
  apply sum_congr rfl;intro i _
  simp only [map_mul,map_pow,inc_emb,hn i,labA,Sum.elim_inl,mul_pow,eps]
  have e := pow_add (inc (Polynomial.X : Polynomial (K a d))) (min i.2.2.val a) (i.2.2.val-a)
  rw [show min i.2.2.val a+(i.2.2.val-a)=i.2.2.val by omega] at e
  rw [e];ring

theorem edge_diag (P : Coeff a d j) (m : ℕ) (q : A d) (p : A a) (t : A d) :
    (last P p q).coeff m =
      lead (atOrder P m) q p t p + edge P m q p t p := by
  simp only [last,finsetSum_coeff,lead,edge,Finset.sum_apply,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [coeff_mul_X_pow']
  unfold edgePart
  split_ifs <;> try omega
  all_goals simp only [coeff_C_mul,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mono,atOrder,
    zero_add,add_zero,pow_zero,pow_add]
  all_goals first
    | rw [show i.2.2.val-a=0 by omega,Nat.sub_zero];ring
    | rw [show s (d:=d) p ^ i.2.2.val = s p ^ (i.2.2.val-a) * s p ^ a by
        rw [← pow_add,Nat.sub_add_cancel (by omega)]]; ring

end
end Harborth.EvenGrid.Positive
end

/-! ### Residual -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

theorem rest_edge (P : Coeff a d j) (m : ℕ) (hm : m ≤ j) :
    Special.rest a d (edge P m) = edge P m := by
  rw [edge,map_sum]
  apply sum_congr rfl
  intro i _
  rw [edgePart]
  split
  · rw [map_smul,rest_mono _ _ _ (by omega)]
    simp only [normal,Nat.add_sub_cancel,min_eq_right (by omega : a ≤ i.1.val+(i.2.2.val-a)+a)]
  rw [map_zero]

theorem order_eq (hf : f ∈ specA D j) (hn : Normalized f P)
    (m : ℕ) (hm : m ≤ j) :
    Special.xi a d * Special.P a d j (atOrder P m) + edge P m = lead (atOrder P m) := by
  have eq : Special.rest a d (lead (atOrder P m)) = Special.rest a d (edge P m) := by
    funext q p t r
    have h (b : A a) : lead (atOrder P m) q b t b = edge P m q b t b := by
      apply CharTwo.add_eq_zero.mp
      rw [← edge_diag,last_zero hf hn,Polynomial.coeff_zero]
    simp only [Special.rest,LinearMap.coe_mk,AddHom.coe_mk,h]
  rw [rest_edge P m hm] at eq
  rw [← eq,p_eq]

end
end Harborth.EvenGrid.Positive
end

/-! ### Numerator -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

def first (P : Coeff a d j) (m : ℕ) := X a d j (atOrder P m)
def kappa (P : Coeff a d j) (m : ℕ) := first P m + second P m
def correction (P : Coeff a d j) (m : ℕ) := xp a d * second P m

theorem num (P : Coeff a d j) (m : ℕ) :
    coeffs (numerator P) m =
      powT a d * lead (atOrder P m) + sr a d * Y a d j (atOrder P m) := by
  funext q p t r
  simp only [coeffs,numerator,Polynomial.finsetSum_coeff,Polynomial.coeff_mul_C,Pi.add_apply,
    Pi.mul_apply,powT,lead,Finset.sum_apply,Y,LinearMap.sum_apply,LinearMap.smulRight_apply,
    LinearMap.proj_apply,sr,mul_sum,← sum_add_distrib,atOrder]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.2.2.val ≤ a
  · simp only [if_pos hi,if_neg (not_lt.mpr hi),sh,mono,Pi.smul_apply,smul_eq_mul,
      Pi.zero_apply,Nat.sub_eq_zero_of_le hi,Nat.sub_zero,min_eq_left hi,pow_zero]; ring
  have hp := p.isLt
  simp only [if_neg hi,if_pos (lt_of_not_ge hi),sh,mono,yp,Pi.smul_apply,
    smul_eq_mul,Pi.zero_apply,min_eq_right (le_of_not_ge hi)]
  rw [show d-1-(i.2.2.val-a) = a+d-1-i.2.2.val by omega,
    show s (d:=d) r ^ a = s r ^ (a-1) * s r by rw [← pow_succ]; congr 1;omega]
  ring

variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}
theorem num_eq (hf : f ∈ specA D j) (hn : Normalized f P)
    (m : ℕ) (hm : m ≤ j) :
    coeffs (numerator P) m + correction P m =
      Special.xi a d * kappa P m +
        (powT a d * edge P m + sr a d * (second P m + Y a d j (atOrder P m))) := by
  rw [num,← order_eq hf hn m hm]
  have e : Special.xi a d = xp a d + sr a d := rfl
  change _ + xp a d * second P m =
    Special.xi a d * (powT a d * Special.P a d j (atOrder P m) + second P m) + _
  rw [e]
  funext q p t r
  simp only [Pi.mul_apply,Pi.add_apply]
  ring_nf
  simp [CharTwo.two_eq_zero]

end
end Harborth.EvenGrid.Positive
end
