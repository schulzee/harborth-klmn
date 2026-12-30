import Harborth.Tools.Formula
import Harborth.Count.Common.Path
import Harborth.Count.Even.Restrict
import Harborth.Count.Odd.Moment
import Harborth.Tables.Count
import Harborth.Count.Common.Slot

/-!
# The count for an even grid: Paths
Paper: Section `sec:count`, Proposition `prop:redfirst`.
Parts: Merged, Count, Total, Charges, Paths, Transfer, Forms, Special. Defines `ExactGrid`: the
first inequality on one even grid (Theorem `thm:first`), as a property.
-/

/-! ### Merged -/
section
namespace Harborth.EvenGrid
open Finset Harborth.Chains Harborth.Chains.Pencil Harborth.Upper Harborth.Cycles
open Common (A T F BipTable)
noncomputable section
variable {l m n k a d : ℕ}
variable (ix : A k ≃ Fin l ⊕ Fin m)

def edge (p : A k × Fin n) : Edge l m n := starC p.2 (ix p.1)

theorem edge_closed (x : A k × Fin n → F) (r : ∀ p, ∑ i, x (p,i) = 0)
    (c : ∀ i, ∑ p, x (p,i) = 0) : Closed (edge ix) x := by
  intro f
  let g : A k → F := fun p => f (Sum.elim Sum.inl (fun j => .inr (.inl j)) (ix p))
  let h : Fin n → F := fun i => f (.inr (.inr i))
  have ends_eq (p : A k) (i : Fin n) :
      f (PL.first (edge ix (p,i))) + f (PL.lastV (edge ix (p,i))) = g p + h i := by
    unfold g h edge
    cases ix p <;> simp [PL.first,PL.lastV,ends,starC,add_comm]
  rw [Fintype.sum_prod_type]
  simp only [ends_eq,mul_add,sum_add_distrib]
  rw [sum_comm (f:=fun p i => x (p,i) * h i)]
  simp [← sum_mul,r,c]

theorem edge_sep (p q : A k) (i j : Fin n) :
    Independent (edge ix (p,i)) (edge ix (q,j)) ↔ p ≠ q ∧ i ≠ j := by
  rw [← ix.injective.ne_iff]
  unfold edge
  cases ix p <;> cases ix q <;> simp [Independent,starC,ends,and_comm]

theorem edge_inj : Function.Injective (edge (n:=n) ix) := by
  rintro ⟨p,i⟩ ⟨q,j⟩
  rw [Prod.mk.injEq,← ix.injective.eq_iff]
  unfold edge
  cases ix p <;> cases ix q <;> simp [starC,and_comm]

def merged (B : Strip.B1 F l m n) : BipTable k (Fin n) where
  R e f := B.bit (edge ix e) (edge ix f)
  incident i p q hne := by
    apply B.adj
    · exact (edge_inj ix).ne (by simp [hne])
    · simp [edge_sep]
  separate i j p q hi hp := B.disjoint _ _ ((edge_sep ..).mpr ⟨hp,hi⟩)
  cycles u v ur uc vr vc := products _ B (edge_closed ix u ur uc) (edge_closed ix v vr vc)

def index (a d : ℕ) : A (a+d) ≃ Common.T a d :=
  (Fintype.equivFinOfCardEq (by simp [A,Common.T]; omega)).symm

end
end Harborth.EvenGrid
end

/-! ### Count -/
section
namespace Harborth.EvenGrid
open Finset Harborth.Chains.Pencil Harborth.Upper
open Common (A F BipTable)
noncomputable section
open scoped Classical
variable {l m n k : ℕ} (B : Strip.B1 F l m n)

def hit (e f : Edge l m n) : ℤ := if Independent e f ∧ B.bit e f = 1 then 1 else 0

theorem hit_swap (e f : Edge l m n) : hit B e f = hit B f e := by
  have equiv : Independent e f ↔ Independent f e := by
    simp only [Independent,ne_comm]; tauto
  by_cases h : Independent e f
  · simp only [hit,B.disjoint _ _ h,equiv]
  simp [hit,h,mt equiv.mpr h]

variable (ix : A k ≃ Fin l ⊕ Fin m)
abbrev Grid (l m : ℕ) := Fin l × Fin m
abbrev TC (k n : ℕ) := A k × Fin n

def mix : ℤ :=
  ∑ p : Grid l m, ∑ q : TC k n, hit B (.inl p) (edge ix q)

theorem sum_edges (f : Edge l m n → ℤ) :
    ∑ e, f e = ∑ p : Grid l m, f (.inl p) + ∑ q : TC k n, f (edge ix q) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,edge]
  rw [Equiv.sum_comp ix (fun t => ∑ j, f (starC j t))]
  simp only [Fintype.sum_sum_type,starC,Sum.elim_inl,Sum.elim_inr]
  rw [sum_comm (f:=fun i j => f (.inr (.inr (j,i)))),add_comm (∑ x : Fin n, _)]

theorem split_hits :
    ∑ e, ∑ f, hit B e f =
      (∑ p : Grid l m, ∑ q : Grid l m, hit B (.inl p) (.inl q)) +
      (∑ p : TC k n, ∑ q : TC k n, hit B (edge ix p) (edge ix q)) + 2*mix B ix := by
  rw [sum_edges ix]
  simp_rw [sum_edges ix (fun f => hit B _ f),sum_add_distrib]
  have h : ∑ q : TC k n, ∑ p : Grid l m, hit B (edge ix q) (.inl p) = mix B ix := by
    rw [sum_comm]
    simp_rw [hit_swap B (edge ix _) (.inl _)]
    rfl
  rw [h]
  unfold mix
  ring

theorem half_hits {ι : Type} [Fintype ι] (e : ι → Edge l m n) (v : ι → ℕ)
    (hv : ∀ i j, Independent (e i) (e j) → v i ≠ v j) :
    ∑ i, ∑ j, hit B (e i) (e j) =
      2*(∑ i, ∑ j, if v i < v j then hit B (e i) (e j) else 0) := by
  let g (i j : ι) := if v i < v j then hit B (e i) (e j) else 0
  have split (p q : ι) : hit B (e p) (e q) = g p q + g q p := by
    rcases lt_trichotomy (v p) (v q) with h|h|h
    · simp [g,h,not_lt.mpr h.le]
    · simp [g,hit,h,mt (hv p q) (not_not.mpr h)]
    · simp [g,h,not_lt.mpr h.le,hit_swap B (e q)]
  conv_lhs => simp only [split,sum_add_distrib]
  rw [sum_comm (f:=fun p q => g q p),← two_mul]

end
end Harborth.EvenGrid
end

/-! ### Total -/
section
namespace Harborth.EvenGrid
open Finset Harborth.Chains.Pencil Harborth.Upper
open Common (A F BipTable gridCount)
noncomputable section
open scoped Classical
variable {l m n k a d : ℕ} (B : Strip.B1 F l m n)
variable (ix : A k ≃ Fin l ⊕ Fin m)

theorem tc_count :
    ∑ p : TC k n, ∑ q : TC k n, hit B (edge ix p) (edge ix q) = 2*(merged ix B).count := by
  have sep : ∀ p q : TC k n, Independent (edge ix p) (edge ix q) → p.1.val ≠ q.1.val := by
    rintro ⟨p,i⟩ ⟨q,j⟩ h
    exact fun e => ((edge_sep ..).mp h).1 (Fin.ext e)
  rw [half_hits B _ (fun p => p.1.val) sep]
  congr 1
  let g (p q : TC k n) := if p.1.val < q.1.val then hit B (edge ix p) (edge ix q) else 0
  change ∑ p, ∑ q, g p q = _
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]
  unfold BipTable.count
  refine sum_congr rfl fun i _ => ?_
  have commute (p : A k) : (∑ q, ∑ j, g (p,i) (q,j)) = ∑ j, ∑ q, g (p,i) (q,j) := sum_comm
  simp_rw [commute]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [g,hit,h,edge_sep]
  simp only [h,if_false,BipTable.oneWay,card_filter,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero,Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases e : p < q
  · simp [g,hit,edge_sep,e,e.ne,h,merged]
  simp [g,e]

variable (C : EvenGrid.Table a d n) (b : Fin n)

theorem ab_count :
    ∑ p : Grid (2*a) (2*d), ∑ q : Grid (2*a) (2*d), hit C (.inl p) (.inl q) =
    2*(gridCount (grid b C):ℤ) := by
  have sep : ∀ p q : Grid (2*a) (2*d),
      Independent (n:=n) (.inl p) (.inl q) → p.1.val ≠ q.1.val := by
    intro p q h e
    exact h.1 (congrArg Sum.inl (Fin.ext e))
  rw [half_hits C _ (fun p => p.1.val) sep]
  congr 1
  unfold gridCount
  conv_rhs => rw [card_filter,Nat.cast_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases h : p.1 < q.1
  · simp [hit,Independent,ends,grid,embed,h,h.ne,show p.1.val < q.1.val from h]
  simp [h,show ¬p.1.val < q.1.val from h]

theorem full_count :
    (OddGrid.fullCount C:ℤ) =
      gridCount (grid b C) + (merged (index a d) C).count + mix C (index a d) := by
  have h := split_hits C (index a d)
  rw [ab_count C b,tc_count] at h
  let s := ∑ e, ∑ f, if Independent e f ∧ C.bit e f = 1 then 1 else 0
  have e : (s:ℤ) = ∑ i, ∑ j, hit C i j := by
    simp only [s,hit,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  change ((s/2:ℕ):ℤ) = _
  omega

end
end Harborth.EvenGrid
end

/-! ### Charges -/
section
namespace Harborth.EvenGrid
open Finset Common

def charge (n t e : ℕ) : ℤ :=
  max ((n/2 : ℕ) - (t:ℤ) - e) 0 + max ((n/2 : ℕ) - (t:ℤ) - (n-e:ℤ)) 0

def cost (n : ℕ) (m : ℕ → ℤ) (t : ℕ) : ℤ :=
  ∑ e ∈ range (n+1), charge n t e * m e

theorem charge_nonneg (n t e : ℕ) : 0 ≤ charge n t e := by
  unfold charge; omega

theorem cost_nonneg (n t : ℕ) {m : ℕ → ℤ} (hm : ∀ e, 0 ≤ m e) :
    0 ≤ cost n m t :=
  sum_nonneg fun e _ => mul_nonneg (charge_nonneg ..) (hm e)

theorem telescope (n e : ℕ) (he : e ≤ n) :
    2*(∑ t ∈ range (n/2), charge n t e) = charge n 0 e * (charge n 0 e + 1) := by
  let q (t : ℕ) := charge n t e * (charge n t e + 1)
  have step (t : ℕ) : 2 * charge n t e = q t - q (t+1) := by
    unfold q
    by_cases h : charge n t e = 0
    · have h' : charge n (t+1) e = 0 := by unfold charge at *; omega
      rw [h,h']; ring
    have h' : charge n (t+1) e = charge n t e - 1 := by unfold charge at *; omega
    rw [h']; ring
  rw [mul_sum,sum_congr rfl (fun t _ => step t),sum_range_sub']
  have endval : charge n (n/2) e = 0 := by unfold charge; omega
  unfold q
  rw [endval]; ring

theorem charge_square (n e : ℕ) :
    ((2:ℤ)*e-n)^2 - Parity.eps n =
    4*charge n 0 e * (charge n 0 e + (n%2 : ℕ)) := by
  have h : |(2:ℤ)*e-n| = 2*charge n 0 e + (n%2 : ℕ) := by
    unfold charge
    rw [abs_eq_max_neg]; omega
  unfold Parity.eps
  rw [← sq_abs, h]
  rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with r|r <;> rw [r] <;> push_cast <;> ring

theorem cost_sum (n : ℕ) (m : ℕ → ℤ) :
    8*(∑ t ∈ range (n/2), cost n m t) - 4*(1-Parity.eps n)*cost n m 0 =
      BipTable.eightVariance n m := by
  unfold cost BipTable.eightVariance
  rw [sum_comm,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro e he
  rw [← sum_mul,charge_square]
  unfold Parity.eps
  have h := telescope n e (by simp only [mem_range] at he; omega)
  linear_combination 4*m e*h

end Harborth.EvenGrid
end

/-! ### Paths -/
section
namespace Harborth.EvenGrid
open Finset Common
variable {a d n : ℕ}

theorem levels (G : B1 a d) (r : ℕ) :
    ∑ t ∈ range r, (sigma G (t+1) : ℤ) ≤ ∑ j ∈ Icc 1 (min a d-1), (sigma G j : ℤ) := by
  let u := (range r).image (fun t => t+1)
  let S := Icc 1 (min a d-1)
  have e : ∑ t ∈ range r, (sigma G (t+1) : ℤ) = ∑ j ∈ u, (sigma G j : ℤ) :=
    (sum_image (f:=fun j => (sigma G j : ℤ)) (by intro x _ y _ h; dsimp at h; omega)).symm
  rw [e,← sum_subset (inter_subset_left (s₁:=u) (s₂:=S)) (by
    intro j hj h
    obtain ⟨t,_,rfl⟩ := mem_image.mp hj
    have h' : t+1 ∉ S := fun ht => h (mem_inter.mpr ⟨mem_image.mpr ⟨t,by assumption,rfl⟩,ht⟩)
    simp only [S,mem_Icc] at h'
    rw [sigma_zero G _ (by omega),Nat.cast_zero])]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (by intros; positivity)

noncomputable def tail (G : B1 a d) := ∑ j ∈ Icc 1 (min a d-1), (sigma G j : ℤ)

structure Moves (G : B1 a d) (n : ℕ) (m : ℕ → ℤ) (b : ℕ → ℕ → ℤ) : Prop where
  stop : ∀ l, b l 0 = 0
  eval : ∀ l ω, ω < n/2 → b l (ω+1) ≤ sigma G l + b l ω
  diag : ∀ l t, t < n/2 → b l (n/2-t) ≤ cost n m t + b (l+1) (n/2-t)

variable {G : B1 a d} {m : ℕ → ℤ} {b : ℕ → ℕ → ℤ}

theorem diag_first (h : Moves G n m b) :
    b 0 (n/2) ≤ tail G + ∑ t ∈ range (n/2), cost n m t := by
  let f := fun t => b t (n/2-t)
  have step (t : ℕ) (ht : t ∈ range (n/2)) :
      f t - f (t+1) ≤ (sigma G (t+1) : ℤ) + cost n m t := by
    rw [mem_range] at ht
    have u := h.eval (t+1) (n/2-(t+1)) (by omega)
    rw [show n/2-(t+1)+1 = n/2-t by omega] at u
    unfold f
    linarith only [u,h.diag t t ht]
  have e := sum_le_sum step
  rw [sum_range_sub',sum_add_distrib] at e
  simp only [f,tsub_zero,tsub_self,h.stop] at e
  exact e.trans (add_le_add_left (levels G _) _)

theorem eval_first (h : Moves G n m b) :
    b 0 (n/2) ≤ sigma G 0 + tail G + (∑ t ∈ range (n/2), cost n m t) - cost n m 0 := by
  let f := fun t => b t (n/2-t)
  have step (t : ℕ) (ht : t ∈ range (n/2)) :
      f t - f (t+1) ≤ (sigma G t : ℤ) + cost n m (t+1) := by
    rw [mem_range] at ht
    have u := h.eval t (n/2-(t+1)) (by omega)
    rw [show n/2-(t+1)+1 = n/2-t by omega] at u
    unfold f
    by_cases q : t+1 < n/2
    · linarith only [u,h.diag t (t+1) q]
    have z : cost n m (t+1) = 0 := by
      apply sum_eq_zero
      intro e he
      rw [mem_range] at he
      exact mul_eq_zero_of_left (by unfold charge; omega) _
    rw [show n/2-(t+1)=0 by omega,h.stop] at u ⊢
    rw [z]; omega
  have e := sum_le_sum step
  rw [sum_range_sub',sum_add_distrib] at e
  simp only [f,tsub_zero,tsub_self,h.stop] at e
  have z : cost n m (n/2) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    exact mul_eq_zero_of_left (by unfold charge; omega) _
  have p := sum_range_succ' (cost n m) (n/2)
  rw [sum_range_succ,z] at p
  have q := sum_range_succ' (fun i => (sigma G i : ℤ)) (n/2)
  rw [sum_range_succ] at q
  unfold tail
  linarith only [e,p,q,levels G (n/2),Int.natCast_nonneg (sigma G (n/2))]

end Harborth.EvenGrid
end

/-! ### Transfer -/
section
namespace Harborth.EvenGrid
open Finset Common Harborth.Formula
variable {a d n : ℕ} {G : B1 a d} {m : ℕ → ℤ} {b : ℕ → ℕ → ℤ}

/-- Cost bound for the complementary cut. The odd extra move costs half σ(0). -/
theorem complementary (h : Moves G n m b) {cut : ℤ}
    (start : 2*cut ≤ 2*b 0 (n/2) + Parity.eps n * sigma G 0) :
    8*cut ≤ 4*twiceSigma G + BipTable.eightVariance n m := by
  have s : (twiceSigma G:ℤ) = sigma G 0 + 2*tail G := by
    simp [twiceSigma,tail]
  rw [← cost_sum,s]
  rcases (show Parity.eps n = 0 ∨ Parity.eps n = 1 by unfold Parity.eps; omega) with e|e
  · rw [e] at start ⊢
    linarith only [start,diag_first h,eval_first h]
  · rw [e] at start ⊢
    linarith only [start,diag_first h]

def tau (a d n : ℕ) : ℤ := (a:ℤ)*d*n*(a+d-2)

theorem two_z (a : ℕ) : (z (2*a):ℤ) = (a:ℤ)*(a-1) := by
  have h := Parity.z_fourfold (2*a)
  rw [Parity.eps_two] at h
  push_cast at h
  linarith

theorem split_H (a d n : ℕ) :
    (H (2*a) (2*d) n:ℤ) =
      (a:ℤ)*(a-1)*d*(d-1) + z (2*(a+d))*(z n:ℤ) + tau a d n := by
  have half (u : ℕ) : 2*u*n/2 = u*n := by rw [mul_assoc]; omega
  rw [H,half,half,Nat.mul_add 2 a d,z_add]
  push_cast
  rw [two_z,two_z]
  unfold tau
  ring

/-- The exact two-even transfer, before the theorem on ordered zeros.
The mixed count, the two moves and the list bound are explicit inputs. -/
theorem transfer (h : Moves G n m b) {cut mix tc : ℤ}
    (start : 2*cut ≤ 2*b 0 (n/2) + Parity.eps n * sigma G 0)
    (mixed : tau a d n ≤ mix + cut) :
    4*(2*excess G - twiceSigma G) +
        (8*(tc - z (2*(a+d))*(z n:ℤ)) - BipTable.eightVariance n m) ≤
      8*((gridCount G:ℤ)+tc+mix - H (2*a) (2*d) n) := by
  rw [split_H]
  unfold excess
  linarith only [mixed,complementary h start]

/-- The two identities, in doubled integral units. -/
def ExactGrid : Prop :=
  ∀ {a d : ℕ}, 2 ≤ a → 2 ≤ d → ∀ G : B1 a d,
    (twiceSigma G:ℤ) ≤ 2*excess G

end Harborth.EvenGrid
end

/-! ### Forms -/
section
namespace Harborth.EvenGrid.TraceSystem
open Common Finset Matrix Harborth.Lists.Positive.Filtration
noncomputable section
variable {k n t : ℕ} {Z : Type} [Field Z] [Algebra F Z] [CharP Z 2]

abbrev Left (k t : ℕ) := Fin k × Fin t
abbrev Right (k n t : ℕ) := Fin k × Fin (n-t)
abbrev Coord (k n t : ℕ) := Left k t ⊕ Right k n t
variable (B : BipTable k (Fin n)) (l : A k → Z) (y : Fin n → Z) (b : Fin n)

def coeff (r : A k) (i : Right k n t) (j : Left k t) : Z :=
  ∑ c, ∑ s, weight y c * y c ^ i.2.val * weight l s * l s ^ i.1.val *
    algebraMap F Z (B.R (r,b) (s,c)) * (l s ^ j.1.val * y c ^ j.2.val)

def residual (r : A k) (i : Right k n t) : Coord k n t → Z :=
  Sum.elim (coeff B l y b r i) (fun j => if j = i then 1 else 0)

def P (t : ℕ) (r : A k) : Matrix (Fin t ⊕ Right k n t) (Coord k n t) Z :=
  Matrix.of (Sum.elim (fun h => Sum.elim (fun j => if j.2 = h then l r ^ j.1.val else 0)
    (fun _ => 0)) (residual B l y b r))

def Q (t : ℕ) (r : A k) : Matrix (Right k n t) (Coord k n t) Z :=
  Matrix.of fun i j => residual B l y b r i j +
    l r ^ i.1.val * residual B l y b r (⟨0,by have h := i.1.isLt; omega⟩,i.2) j

def Pspace (x : A k → Z) (t : ℕ) :=
  space x (fun r => LinearMap.ker (P B l y b t r).mulVecLin) (k-1)
def Qspace (x : A k → Z) (t : ℕ) :=
  space x (fun r => LinearMap.ker (Q B l y b t r).mulVecLin) (k-1)

def diff (r : A k) (v : Coord k n t → Z) (i : Right k n t) :=
  (∑ j, coeff B l y b r i j * v (.inl j)) + v (.inr i)

omit [CharP Z 2] in
theorem dot_residual (r : A k) (v : Coord k n t → Z) (i : Right k n t) :
    (residual B l y b r i) ⬝ᵥ v = diff B l y b r v i := by
  simp only [dotProduct,residual,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true,diff]

omit [CharP Z 2] in
theorem mem_P (r : A k) (v : Coord k n t → Z) :
    v ∈ LinearMap.ker (P B l y b t r).mulVecLin ↔
      (∀ m : Fin t, ∑ h : Fin k, l r ^ h.val * v (.inl (h,m)) = 0) ∧
      ∀ i, diff B l y b r v i = 0 := by
  rw [LinearMap.mem_ker,mulVecLin_apply,funext_iff,Sum.forall]
  simp only [mulVec,P,of_apply,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,dot_residual]
  simp only [dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,Sum.elim_inr,
    ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,sum_const_zero,add_zero]

theorem mem_Q (r : A k) (v : Coord k n t → Z) :
    v ∈ LinearMap.ker (Q B l y b t r).mulVecLin ↔
      ∀ i, diff B l y b r v i = l r ^ i.1.val * diff B l y b r v (⟨0,by have h := i.1.isLt; omega⟩,i.2) := by
  rw [LinearMap.mem_ker,mulVecLin_apply,funext_iff]
  apply forall_congr'
  intro i
  conv_rhs => rw [← CharTwo.add_eq_zero]
  simp only [mulVec,Q,of_apply,Pi.zero_apply,← dot_residual,dotProduct,add_mul,
    sum_add_distrib,mul_sum,mul_assoc]

end
end Harborth.EvenGrid.TraceSystem
end

/-! ### Special -/
section
namespace Harborth.EvenGrid.TraceSystem
open Common Finset Module
noncomputable section
variable {k n t : ℕ} {Z : Type} [Field Z] [Algebra F Z]
    (B : BipTable k (Fin n)) (l : A k → Z) (y : Fin n → Z) (b : Fin n)
    (x : A k → Z)
abbrev ground := IntermediateField.adjoin F (Set.range l)
theorem label_mem (r : A k) : l r ∈ ground l :=
  IntermediateField.subset_adjoin F _ ⟨r,rfl⟩

theorem weight_mem {I : Type} [Fintype I] [DecidableEq I] {v : I → Z}
    (hv : ∀ i, v i ∈ ground l) (i : I) : weight v i ∈ ground l := by
  exact (ground l).prod_mem fun j _ => (ground l).inv_mem ((ground l).add_mem (hv i) (hv j))

variable (hy : ∀ c, y c ∈ ground l)
include hy

theorem coeff_mem (r : A k) (i : Right k n t) (j : Left k t) :
    coeff B l y b r i j ∈ ground l := by
  let L := ground l
  refine L.sum_mem fun c _ => L.sum_mem fun s _ => ?_
  exact L.mul_mem (L.mul_mem (L.mul_mem (L.mul_mem
    (L.mul_mem (weight_mem l hy c) (L.toSubfield.pow_mem (hy c) _))
    (weight_mem l (label_mem l) s)) (L.toSubfield.pow_mem (label_mem l s) _))
    (L.algebraMap_mem _))
    (L.mul_mem (L.toSubfield.pow_mem (label_mem l s) _) (L.toSubfield.pow_mem (hy c) _))

theorem residual_mem (r : A k) (i : Right k n t) (j : Coord k n t) :
    residual B l y b r i j ∈ ground l := by
  cases j with
  | inl j => exact coeff_mem B l y b hy r i j
  | inr j => simp only [residual,Sum.elim_inr]; split <;> simp

theorem specializeP (hx : AlgebraicIndependent F (Sum.elim x l)) (t : ℕ) :
    finrank Z (Pspace B l y b x t) ≤ finrank Z (Pspace B l y b l t) := by
  apply OddGrid.specialize x l (P B l y b t) (k-1) hx
  rintro r (h|i) j
  · cases j <;> simp only [P,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr]
    · split
      · exact (ground l).toSubfield.pow_mem (label_mem l r) _
      · exact (ground l).zero_mem
    · exact (ground l).zero_mem
  · exact residual_mem B l y b hy r i j

theorem specializeQ (hx : AlgebraicIndependent F (Sum.elim x l)) (t : ℕ) :
    finrank Z (Qspace B l y b x t) ≤ finrank Z (Qspace B l y b l t) := by
  apply OddGrid.specialize x l (Q B l y b t) (k-1) hx
  intro r i j
  simp only [Q,Matrix.of_apply]
  exact (ground l).add_mem (residual_mem B l y b hy r i j)
    ((ground l).mul_mem ((ground l).toSubfield.pow_mem (label_mem l r) _) (residual_mem B l y b hy r _ j))

end
end Harborth.EvenGrid.TraceSystem
end
