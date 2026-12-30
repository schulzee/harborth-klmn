import Harborth.Count.Even.Restrict
import Harborth.Count.Even.Paths
import Harborth.EvenGrid.Dual

/-!
# The count for an even grid: Quotient
Paper: Section `sec:count`, Proposition `prop:redfirst`.
Parts: Hub, Values, Support, Reduction, Eval, Pool, Recover, Shift, Quotient, Unique, QMoment,
QMatrix, QBound. Main result: `reduction`.
-/

/-! ### Hub -/
section
namespace Harborth.EvenGrid
open Common Finset Harborth.Chains.Pencil
noncomputable section
variable {a d n j : ℕ}
theorem mask_sum (B : EvenGrid.Table a d n) (b c : Fin n) (t : T a d)
    (X : A a → K a d) (Y : A d → K a d) (Z : T a d → K a d)
    (hx : ∑ p, X p = 0) (hy : ∑ q, Y q = 0) (hz : ∑ r, Z r = 0) :
    ∑ p, ∑ q, ∑ r, X p * Y q * Z r * changeBit B b c (.inl (p,q)) r = 0 := by
  conv_lhs =>
    enter [2,p,2,q,2,r,2]
    rw [mask_change B b c p q r t]
  simp only [mul_add,sum_add_distrib]
  have h₁ (p : A a) (q : A d) :
      ∑ r, X p * Y q * Z r * changeBit B b c (.inl (p,q)) t = 0 := by
    rw [← sum_mul,← mul_sum,hz,mul_zero,zero_mul]
  have h₂ (p : A a) : ∑ q, ∑ r, X p * Y q * Z r * changeStar B b c (.inl p) r t = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro r _
    rw [← sum_mul,← sum_mul,← mul_sum,hy,mul_zero,zero_mul,zero_mul]
  simp only [h₁,h₂,sum_const_zero,zero_add]
  rw [sum_comm]
  apply sum_eq_zero
  intro q _
  rw [sum_comm]
  apply sum_eq_zero
  intro r _
  rw [← sum_mul,← sum_mul,← sum_mul,hx,zero_mul,zero_mul,zero_mul]

theorem low_power {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → K a d}
    (hx : Function.Injective x) {m : ℕ} (hm : m+1 < Fintype.card ι) :
    ∑ i, weight x i * x i ^ m = 0 := by
  rw [power hx m (by omega),if_neg hm.ne]

set_option maxHeartbeats 700000 in
theorem hub_moments (B : EvenGrid.Table a d n) (b c : Fin n) :
    Common.moments (grid c B) j = Common.moments (grid b B) j := by
  ext h i
  let X (p : A a) := weight (s (d:=d)) p * s p ^ (h.1.val+i.1.val)
  let Y (q : A d) := weight (u (a:=a)) q * u q ^ (h.2.1.val+i.2.1.val)
  let Z (r : T a d) := weight lam r * lam r ^ (h.2.2.val+i.2.2.val)
  have hx : ∑ p, X p = 0 :=
    low_power (node_injective.comp (Sum.inl_injective.comp Sum.inl_injective))
      (m:=h.1.val+i.1.val) (by simp [A]; omega)
  have hy : ∑ q, Y q = 0 :=
    low_power (node_injective.comp (Sum.inl_injective.comp Sum.inr_injective))
      (m:=h.2.1.val+i.2.1.val) (by simp [A]; omega)
  have hz : ∑ r, Z r = 0 :=
    low_power (node_injective.comp Sum.inr_injective)
      (m:=h.2.2.val+i.2.2.val) (by simp [A,T]; omega)
  let t : T a d := .inl ⟨0,by have hh := i.1.isLt; omega⟩
  rw [← sub_eq_zero,CharTwo.sub_eq_add]
  refine Eq.trans ?_ (mask_sum B b c t X Y Z hx hy hz)
  simp only [Common.moments,Matrix.of_apply,← sum_add_distrib]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
  simp only [grid,embed,Sum.elim_inl,Sum.elim_inr,changeBit,entry,X,Y,Z]
  ring

end
end Harborth.EvenGrid
end

/-! ### Values -/
section
namespace Harborth.EvenGrid
open Common Common.Cube Finset Matrix
noncomputable section
variable {a d j : ℕ} {f : Coef a d j}

theorem vanA (h : f ∈ LinearMap.ker (zeroA a d j).mulVecLin) (p : A a) (q : A d) :
    value f p q (lam (.inl p)) = 0 := by
  let Z := (zeroA a d j).mulVecLin f
  have hZ : Z = 0 := h
  have e : value f p q (lam (.inl p)) =
      ∑ r : Fin (d-j), (u q) ^ r.val * Z (p,r) := by
    simp only [Z,mulVecLin_apply,mulVec,dotProduct,zeroA,of_apply,mul_sum,ite_mul,mul_ite,
      zero_mul,mul_zero]
    rw [sum_comm]
    unfold value
    apply sum_congr rfl
    intro i _
    rw [sum_ite_eq' _ i.2.1]
    simp only [mem_univ,if_true]
    ring
  simp [e,hZ]

theorem vanB (h : f ∈ LinearMap.ker (zeroB a d j).mulVecLin) (p : A a) (q : A d) :
    value f p q (lam (.inr q)) = 0 := by
  let Z := (zeroB a d j).mulVecLin f
  have hZ : Z = 0 := h
  have e : value f p q (lam (.inr q)) =
      ∑ r : Fin (a-j), (s p) ^ r.val * Z (q,r) := by
    simp only [Z,mulVecLin_apply,mulVec,dotProduct,zeroB,of_apply,mul_sum,ite_mul,mul_ite,
      zero_mul,mul_zero]
    rw [sum_comm]
    unfold value
    apply sum_congr rfl
    intro i _
    rw [sum_ite_eq' _ i.1]
    simp only [mem_univ,if_true]
    ring
  simp [e,hZ]

def term (G : B1 a d) (f : Coef a d j) (p : A a) (q : A d) (r : T a d) :=
  weight (s (d:=d)) p * weight (u (a:=a)) q * weight lam r *
  algebraMap F (K a d) (G.R (.inl (p,q)) (.inr r)) * value f p q (lam r)

theorem eval_moments (G : B1 a d) (f : Coef a d j) (h : Tests a d j) :
    (moments G j).mulVecLin f h =
    ∑ p : A a, ∑ q : A d, ∑ r : T a d,
      term G f p q r * s p ^ h.1.val * u q ^ h.2.1.val * lam r ^ h.2.2.val := by
  simp only [mulVecLin_apply,mulVec,dotProduct,moments,of_apply,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp only [term,value,mul_sum,sum_mul,pow_add]
  apply sum_congr rfl
  intro i _
  ring

end
end Harborth.EvenGrid
end

/-! ### Support -/
section
namespace Harborth.EvenGrid
open Common Common.Cube Finset Matrix
noncomputable section
variable {a d j : ℕ} {f : Coef a d j} {G : B1 a d}

def supported (G : B1 a d) (j : ℕ) : Submodule (K a d) (Coef a d j) where
  carrier := { f | ∀ p q r, r ≠ .inl p → r ≠ .inr q → G.R (.inl (p,q)) (.inr r) = 1 →
    value f p q (lam r) = 0 }
  zero_mem' := by intros p q r _ _ _; simp [value]
  add_mem' := by
    intro f g hf hg p q r e d z
    have h₁ := hf p q r e d z
    have h₂ := hg p q r e d z
    simpa only [value,Pi.add_apply,add_mul,sum_add_distrib,add_zero] using congrArg₂ (· + ·) h₁ h₂
  smul_mem' := by
    intro c f hf p q r e d z
    have h₁ := hf p q r e d z
    simpa only [value,Pi.smul_apply,smul_eq_mul,mul_sum,← mul_assoc,mul_zero] using
      congrArg (c * ·) h₁

theorem off (h : f ∈ supported G j) (p : A a) (q : A d) (r : T a d)
    (e : r ≠ .inl p) (g : r ≠ .inr q) : term G f p q r = 0 := by
  rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide) (G.R (.inl (p,q)) (.inr r)) with hz|hz
  · simp [term,hz]
  simp [term,h p q r e g hz]

theorem includeA (h : f ∈ supported G j) (ha : f ∈ LinearMap.ker (zeroA a d j).mulVecLin) :
    f ∈ spaceA G j := by
  refine ⟨ha,fun z => ∑ p, term G f p z.2 (.inr z.2) * s p ^ z.1.val,?_⟩
  funext i
  rw [eval_moments]
  have reduce (p : A a) (q : A d) (r : T a d) (e : r ≠ .inr q) :
      term G f p q r = 0 := by
    by_cases g : r = .inl p
    · simp [term,g,vanA ha p q]
    exact off h p q r g e
  simp only [mulVecLin_apply,mulVec,dotProduct,rhsA,of_apply,Fintype.sum_prod_type,
    ite_mul,zero_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro q _
  simp only [sum_ite_eq,mem_univ,if_true,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [sum_eq_single (.inr q)]
  · ring
  · intros r _ e; simp [reduce p q r e]
  · simp
theorem includeB (h : f ∈ supported G j) (hb : f ∈ LinearMap.ker (zeroB a d j).mulVecLin) :
    f ∈ spaceB G j := by
  refine ⟨hb,fun z => ∑ q, term G f z.2 q (.inl z.2) * u q ^ z.1.val,?_⟩
  funext i
  rw [eval_moments]
  have reduce (p : A a) (q : A d) (r : T a d) (e : r ≠ .inl p) :
      term G f p q r = 0 := by
    by_cases g : r = .inr q
    · simp [term,g,vanB hb p q]
    exact off h p q r e g
  simp only [mulVecLin_apply,mulVec,dotProduct,rhsB,of_apply,Fintype.sum_prod_type,
    ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  simp only [sum_ite_eq,mem_univ,if_true,mul_sum]
  apply sum_congr rfl
  intro q _
  rw [sum_eq_single (.inl p)]
  · ring
  · intros r _ e; simp [reduce p q r e]
  · simp

end
end Harborth.EvenGrid
end

/-! ### Reduction -/
section
namespace Harborth.EvenGrid
open Common Module Harborth.Lists.Positive.Filtration Harborth.Formula
noncomputable section
variable {a d n : ℕ} {L α : Type} [Field L] [Fintype α]

/-- Input to the complementary cut. The two dimensions are kept separate
because the width of the second space can exceed that of the first. -/
structure Steps (G : B1 a d) (y : Fin n → L) (M : Fin n → Matrix α α L)
    (p q : ℕ → ℕ → ℤ) : Prop where
  stop : ∀ l, p l 0 + q l 0 = 0
  evalA : ∀ l i, i < n → p l (i+1) ≤ finrank (K a d) (spaceA G l) + p l i
  evalB : ∀ l i, i < n → q l (i+1) ≤ finrank (K a d) (spaceB G l) + q l i
  diag : ∀ l i, 1 ≤ i → i < n → p l i + q l i ≤
    D y (graphs M) i + D y (dualGraphs M) i + (p (l+1) i + q (l+1) i)

variable {G : B1 a d} {y : Fin n → L} {M : Fin n → Matrix α α L}
  {p q : ℕ → ℕ → ℤ} [Infinite L]

theorem Steps.moves (h : Steps G y M p q) (hy : Function.Injective y) :
    Moves G n (w (D y (graphs M))) (fun l i => p l i + q l i) where
  stop := h.stop
  eval := by
    intro l i hi
    simp only [sigma,Nat.cast_add]
    linarith only [h.evalA l i (by omega),h.evalB l i (by omega)]
  diag := by
    intro l t ht
    rw [list_cost y M hy ht.le]
    exact h.diag l _ (by omega) (by omega)

omit [Infinite L] in
theorem Steps.start (h : Steps G y M p q) (hk : 2 ≤ a+d) :
    2*(p 0 (n/2) + q 0 (n-n/2)) ≤
      2*(p 0 (n/2) + q 0 (n/2)) + Parity.eps n * sigma G 0 := by
  unfold Parity.eps
  by_cases e : n%2 = 0
  · rw [show n-n/2 = n/2 by omega,e]
    simp
  rw [show n-n/2 = n/2+1 by omega,show n%2 = 1 by omega]
  simp only [sigma,level_zero G hk,Nat.cast_add,Nat.cast_one,one_mul]
  linarith only [h.evalB 0 (n/2) (by omega)]

variable [Algebra F L] [CharP L 2] (B : BipTable (a+d) (Fin n))
    (x : A (a+d) → L) (base : Fin n)

/-- Two-even transfer with the bipartite variance paid, for either parity of n.
The input mixed bound and Steps are the remaining geometric-table interface. -/
theorem reduction (hk : 2 ≤ a+d) (hx : AlgebraicIndependent F x)
    (hy : Function.Injective y) (h : Steps G y (B.cells.block x base) p q)
    {mix : ℤ} (mixed : tau a d n ≤ mix + (p 0 (n/2) + q 0 (n-n/2))) :
    2*excess G - twiceSigma G ≤
      2*((gridCount G:ℤ) + B.count + mix - H (2*a) (2*d) n) := by
  have v := (B.estimate x y hk hx hy base).2
  rw [Fintype.card_fin] at v
  change BipTable.eightVariance n (w (D y (graphs (B.cells.block x base)))) ≤ _ at v
  have r := transfer (h.moves hy) (tc:=B.count) (h.start hk) mixed
  linarith only [v,r]

end
end Harborth.EvenGrid
end

/-! ### Eval -/
section
namespace Harborth.EvenGrid
open Common Common.Cube Harborth.Lists.Positive.Filtration Module
noncomputable section
variable {a d n : ℕ}

theorem eval_step {k I : Type} [Field k] [Infinite k] [Fintype I]
    {y : Fin n → k} (hy : Function.Injective y) (U : Fin n → Submodule k (I → k))
    (W : Submodule k (I → k)) (h : ∀ i, U i ≤ W) {i : ℕ} (hi : i < n) :
    D y U (i+1) ≤ finrank k W + D y U i := by
  obtain ⟨z,hz⟩ := (Set.finite_range y).infinite_compl.nonempty
  have le : (space y U (i+1)).map (ev z) ≤ W := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨b,f⟩ := mem_space.mp hp
    exact mem_inside.mp (inside_of_nodes hy b (by simp; omega) (fun j => h j (f j))) z
  have e := step y U i z (fun i e => hz ⟨i,e⟩)
  have l := Submodule.finrank_mono le
  unfold D
  omega

variable (B : EvenGrid.Table a d n)

def localA (j : ℕ) (c : Fin n) := supported (grid c B) j ⊓ LinearMap.ker (zeroA a d j).mulVecLin
def localB (j : ℕ) (c : Fin n) := supported (grid c B) j ⊓ LinearMap.ker (zeroB a d j).mulVecLin

def dimA (y : Fin n → K a d) (j : ℕ) := D y (localA B j)
def dimB (y : Fin n → K a d) (j : ℕ) := D y (localB B j)

variable {y : Fin n → K a d} (b : Fin n)

theorem evalA [Infinite (K a d)] (hy : Function.Injective y) (j i : ℕ) (hi : i < n) :
    dimA B y j (i+1) ≤ finrank (K a d) (spaceA (grid b B) j) + dimA B y j i := by
  apply eval_step hy _ _ _ hi
  intro c f hf
  have h := includeA hf.1 hf.2
  unfold spaceA at h
  rw [hub_moments B b c] at h
  exact h

theorem evalB [Infinite (K a d)] (hy : Function.Injective y) (j i : ℕ) (hi : i < n) :
    dimB B y j (i+1) ≤ finrank (K a d) (spaceB (grid b B) j) + dimB B y j i := by
  apply eval_step hy _ _ _ hi
  intro c f hf
  have h := includeB hf.1 hf.2
  unfold spaceB at h
  rw [hub_moments B b c] at h
  exact h

end
end Harborth.EvenGrid
end

/-! ### Pool -/
section
namespace Harborth.EvenGrid
open Common Module Harborth.Lists.Positive.Filtration
noncomputable section
variable {a d n t : ℕ}

theorem constant_dim {k I : Type} [Field k] [Fintype I]
    {y : Fin n → k} (hy : Function.Injective y) (ht : t ≤ n) (W : Submodule k (I → k)) :
    finrank k (space y (fun _ => W) t) = t * finrank k W := by
  let z : Fin t → k := y ∘ Fin.castLE ht
  have hz : Function.Injective z := hy.comp (Fin.castLE_injective ht)
  have eq : space y (fun _ => W) t = space z (fun _ => W) t := by
    apply Submodule.ext
    intro f
    rw [mem_space,mem_space]
    constructor
    · exact fun h => ⟨h.1,fun i => h.2 (Fin.castLE ht i)⟩
    · intro h
      have h' := inside_of_nodes hz h.1 (by simp) h.2
      exact ⟨h.1,fun i => mem_inside.mp h' (y i)⟩
  rw [eq]
  have h := space_dim hz (fun _ => W)
  simp at h
  exact (congrArg (fun r => finrank k (space z (fun _ => W) r)) (Fintype.card_fin t).symm).trans h

theorem zeroA_dim (a d : ℕ) :
    a*d*(a+d) ≤ finrank (K a d) (LinearMap.ker (zeroA a d 0).mulVecLin) + 2*a*d := by
  have h := (zeroA a d 0).mulVecLin.finrank_range_add_finrank_ker
  have u := (LinearMap.range (zeroA a d 0).mulVecLin).finrank_le
  simp only [finrank_pi,Box,A,Fintype.card_prod,Fintype.card_fin,Nat.sub_zero] at h u
  rw [mul_assoc]
  rw [← h,add_comm]
  exact Nat.add_le_add_left u _

theorem zeroB_dim (a d : ℕ) :
    a*d*(a+d) ≤ finrank (K a d) (LinearMap.ker (zeroB a d 0).mulVecLin) + 2*a*d := by
  have h := (zeroB a d 0).mulVecLin.finrank_range_add_finrank_ker
  have u := (LinearMap.range (zeroB a d 0).mulVecLin).finrank_le
  simp only [finrank_pi,Box,A,Fintype.card_prod,Fintype.card_fin,Nat.sub_zero] at h u
  rw [mul_assoc,show 2*a*d = 2*d*a by ring]
  rw [← h,add_comm]
  exact Nat.add_le_add_left u _

abbrev PoolA (y : Fin n → K a d) (t : ℕ) :=
  space y (fun _ => LinearMap.ker (zeroA a d 0).mulVecLin) t
abbrev PoolB (y : Fin n → K a d) (t : ℕ) :=
  space y (fun _ => LinearMap.ker (zeroB a d 0).mulVecLin) t

theorem pool_dim {y : Fin n → K a d} (hy : Function.Injective y) (ht : t ≤ n) :
    tau a d n ≤ (finrank (K a d) (PoolA y t):ℤ) + finrank (K a d) (PoolB y (n-t)) := by
  rw [PoolA,PoolB,constant_dim hy ht,constant_dim hy (Nat.sub_le ..)]
  have h₁ := Nat.mul_le_mul_left t (zeroA_dim a d)
  have h₂ := Nat.mul_le_mul_left (n-t) (zeroB_dim a d)
  zify [ht] at h₁ h₂
  push_cast
  rw [Int.natCast_sub ht]
  unfold tau
  linarith only [h₁,h₂]

end
end Harborth.EvenGrid

namespace Harborth.EvenGrid
open Module Finset
noncomputable section
variable {k I V : Type} [Field k] [Fintype I] [AddCommGroup V] [Module k V]
    (w : I → k) (S T : Submodule k V) [FiniteDimensional k S] [FiniteDimensional k T]

def diagForm : LinearMap.BilinForm k (I → k) :=
  LinearMap.mk₂ _ (fun x y => ∑ i, w i * x i * y i)
    (by intros; simp [mul_add,add_mul,sum_add_distrib])
    (by intros; simp only [Pi.smul_apply,smul_eq_mul,mul_sum]; apply sum_congr rfl; intros; ring)
    (by intros; simp [mul_add,sum_add_distrib])
    (by intros; simp only [Pi.smul_apply,smul_eq_mul,mul_sum]; apply sum_congr rfl; intros; ring)

theorem bound_pair (hw : ∀ i, w i ≠ 0) (e : V →ₗ[k] (I → k))
    (h : ∀ f ∈ S, ∀ g ∈ T, ∑ i, w i * e f i * e g i = 0) :
    finrank k S + finrank k T ≤ Fintype.card I +
      (finrank k (S ⊓ LinearMap.ker e : Submodule k V) +
        finrank k (T ⊓ LinearMap.ker e : Submodule k V)) := by
  classical
  have hz : LinearMap.ker (diagForm w) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    funext i
    simpa [diagForm,Pi.single_apply,hw] using LinearMap.congr_fun hf (Pi.single i 1)
  have ht : T.map e ≤ (diagForm w).orthogonal (S.map e) := by
    rintro _ ⟨g,hg,rfl⟩ _ ⟨f,hf,rfl⟩
    exact h f hf g hg
  have pair := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B:=diagForm w) (S.map e)
  rw [hz,inf_bot_eq,finrank_bot,add_zero,finrank_pi] at pair
  have rank (U : Submodule k V) [FiniteDimensional k U] :
      finrank k (U.map e) + finrank k (U ⊓ LinearMap.ker e : Submodule k V) = finrank k U := by
    have r := (e.domRestrict U).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict] at r
    have m : (LinearMap.ker (e.domRestrict U)).map U.subtype = U ⊓ LinearMap.ker e := by
      apply Submodule.ext
      intro x
      exact ⟨by rintro ⟨y,h,rfl⟩; exact ⟨y.property,h⟩,
        fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩⟩
    rw [← m,Submodule.finrank_map_subtype_eq]
    exact r
  have h₁ := rank S
  have h₂ := rank T
  have h₃ := Submodule.finrank_mono ht
  omega

end
end Harborth.EvenGrid
end

/-! ### Recover -/
section
namespace Harborth.EvenGrid
open Common Common.Cube Finset Module Polynomial
noncomputable section
variable {a d j : ℕ}

theorem recover {k : Type} [Field k] {ι : Type} [Fintype ι] {m : ℕ}
    {x : ι → k} (hx : Function.Injective x) (hm : m ≤ Fintype.card ι)
    (f : Fin m → k) (h : ∀ i, ∑ r, f r * x i ^ r.val = 0) : f = 0 := by
  let p := ∑ r, C (f r) * X ^ r.val
  have hp : p.degree < ↑m := by
    rw [← mem_degreeLT]
    apply Submodule.sum_mem
    intro r _
    rw [mem_degreeLT]
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast r.isLt)
  have z : p = 0 := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq univ hx.injOn
    · rw [card_univ]
      exact lt_of_lt_of_le hp (by exact_mod_cast hm)
    · simp
    intro i _
    simpa [p,eval_finsetSum] using h i
  funext i
  have k := congrArg (fun q : k[X] => q.coeff i.val) z
  simpa [p,finsetSum_coeff,coeff_C_mul,coeff_X_pow,Fin.val_inj] using k

theorem sx : Function.Injective (s (a:=a) (d:=d)) :=
  node_injective.comp (Sum.inl_injective.comp Sum.inl_injective)
theorem uy : Function.Injective (u (a:=a) (d:=d)) :=
  node_injective.comp (Sum.inl_injective.comp Sum.inr_injective)
theorem lz : Function.Injective (lam (a:=a) (d:=d)) :=
  node_injective.comp Sum.inr_injective

theorem values_inj {f : Coef a d j} (h : ∀ p q r, value f p q (lam r) = 0) :
    f = 0 := by
  have zz (p : A a) (q : A d) := recover (lz (a:=a) (d:=d)) (m:=a+d)
    (by simp [T,A]; omega)
    (fun r => ∑ i, ∑ l, f (i,l,r) * s p ^ i.val * u q ^ l.val) (by
      intro r
      rw [← h p q r]
      simp only [value,Fintype.sum_prod_type,sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm)
  have yy (p : A a) (r : Fin (a+d)) := recover (uy (a:=a) (d:=d)) (m:=d-j)
    (by simp [A]; omega) (fun l => ∑ i, f (i,l,r) * s p ^ i.val) (by
      intro q
      simp only [sum_mul]
      rw [sum_comm]
      exact congrFun (zz p q) r)
  funext z
  exact congrFun (recover (sx (a:=a) (d:=d)) (m:=a-j)
    (by simp [A]; omega) (fun i => f (i,z.2)) fun p => congrFun (yy p z.2.2) z.2.1) z.1

theorem recoverA {f : Coef a d j} (h : ∀ p q, value f p q (lam (.inl p)) = 0) :
    f ∈ LinearMap.ker (zeroA a d j).mulVecLin := by
  apply LinearMap.mem_ker.mpr
  funext x
  refine congrFun (g:=0) (f:=fun i => (zeroA a d j).mulVecLin f (x.1,i)) ?_ x.2
  apply recover (uy (a:=a) (d:=d)) (by simp [A]; omega)
  intro q
  rw [← h x.1 q]
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,zeroA,Matrix.of_apply,
    sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  unfold value
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq' _ i.2.1]
  simp only [mem_univ,if_true]
  ring

theorem recoverB {f : Coef a d j} (h : ∀ p q, value f p q (lam (.inr q)) = 0) :
    f ∈ LinearMap.ker (zeroB a d j).mulVecLin := by
  apply LinearMap.mem_ker.mpr
  funext x
  refine congrFun (g:=0) (f:=fun i => (zeroB a d j).mulVecLin f (x.1,i)) ?_ x.2
  apply recover (sx (a:=a) (d:=d)) (by simp [A]; omega)
  intro p
  rw [← h p x.1]
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,zeroB,Matrix.of_apply,
    sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  unfold value
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq' _ i.1]
  simp only [mem_univ,if_true]
  ring

end
end Harborth.EvenGrid
end

/-! ### Shift -/
section
namespace Harborth.EvenGrid
open Common Common.Cube Finset Module
noncomputable section
variable {a d j : ℕ}

def raiseX (i : Box a d (j+1)) : Box a d j :=
  (⟨i.1.val+1,by omega⟩,⟨i.2.1.val,by omega⟩,i.2.2)
def raiseY (i : Box a d (j+1)) : Box a d j :=
  (⟨i.1.val,by omega⟩,⟨i.2.1.val+1,by omega⟩,i.2.2)
def shift (a d j : ℕ) : Coef a d (j+1) →ₗ[K a d] Coef a d j where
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

theorem value_shift (f : Coef a d (j+1)) (p : A a) (q : A d) (z : K a d) :
    value (shift a d j f) p q z = (s p + u q)*value f p q z := by
  simp only [value,shift,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.add_apply,
    sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [add_mul,sum_add_distrib,Pi.single_apply,ite_mul,zero_mul,sum_ite_eq',
    mem_univ,if_true,raiseX,raiseY,pow_succ]
  ring

theorem sep_nodes (p : A a) (q : A d) : (s p + u q : K a d) ≠ 0 := by
  rw [Ne,CharTwo.add_eq_zero]
  intro h
  have e := node_injective h
  simp at e

theorem shift_inj : Function.Injective (shift a d j) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f h
  apply values_inj
  intro p q r
  refine (mul_eq_zero.mp ?_).resolve_left (sep_nodes p q)
  rw [← value_shift,h]
  simp [value]

theorem support_shift {f : Coef a d (j+1)} {G : B1 a d}
    (h : shift a d j f ∈ supported G j) : f ∈ supported G (j+1) := by
  intro p q r e g m
  have eq := h p q r e g m
  rw [value_shift] at eq
  exact (mul_eq_zero.mp eq).resolve_left (sep_nodes p q)

theorem shift_localA {n : ℕ} {B : EvenGrid.Table a d n} {c : Fin n} {f : Coef a d (j+1)}
    (h : shift a d j f ∈ localA B j c) : f ∈ localA B (j+1) c := by
  refine ⟨support_shift h.1,recoverA ?_⟩
  intro p q
  have e := vanA h.2 p q
  rw [value_shift] at e
  exact (mul_eq_zero.mp e).resolve_left (sep_nodes p q)

theorem shift_localB {n : ℕ} {B : EvenGrid.Table a d n} {c : Fin n} {f : Coef a d (j+1)}
    (h : shift a d j f ∈ localB B j c) : f ∈ localB B (j+1) c := by
  refine ⟨support_shift h.1,recoverB ?_⟩
  intro p q
  have e := vanB h.2 p q
  rw [value_shift] at e
  exact (mul_eq_zero.mp e).resolve_left (sep_nodes p q)

end
end Harborth.EvenGrid

namespace Harborth.EvenGrid
open Common Common.Cube Finset Module LinearMap
noncomputable section
variable {a d j : ℕ}
abbrev Trace (a d j : ℕ) := Fin ((a-j)+(d-j)-1) × Fin (a+d)
def collapse (i : Box a d j) : Trace a d j :=
  (⟨i.1.val+i.2.1.val,by omega⟩,i.2.2)

def traceMap (a d j : ℕ) : Coef a d j →ₗ[K a d] (Trace a d j → K a d) where
  toFun f := ∑ i, Pi.single (collapse i) (f i)
  map_add' := by intros; simp [Pi.single_add,sum_add_distrib]
  map_smul' := by intros; funext z; simp [Finset.sum_apply,Pi.single_apply,mul_sum,mul_ite]

theorem trace_single (i : Box a d j) (x : K a d) :
    traceMap a d j (Pi.single i x) = Pi.single (collapse i) x := by
  change ∑ r : Box a d j, (Pi.single (collapse r) ((Pi.single i x : Coef a d j) r) : Trace a d j → K a d) = _
  rw [sum_eq_single i]
  · simp
  · intro r _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem trace_surj (hj : j < min a d) : Function.Surjective (traceMap a d j) := by
  have hc : Function.Surjective (collapse (a:=a) (d:=d) (j:=j)) := by
    rintro ⟨t,r⟩
    refine ⟨(⟨min t.val (a-j-1),by omega⟩,⟨t.val-(a-j-1),by omega⟩,r),?_⟩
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

theorem trace_shift (f : Coef a d (j+1)) : traceMap a d j (shift a d j f) = 0 := by
  change traceMap a d j (∑ i, (Pi.single (raiseX i) (f i) + Pi.single (raiseY i) (f i))) = _
  simp only [map_sum,map_add,trace_single]
  refine sum_eq_zero fun i _ => ?_
  have e : collapse (raiseX i) = collapse (raiseY i) := by
    apply Prod.ext
    · apply Fin.ext
      simp only [collapse,raiseX,raiseY]
      omega
    · rfl
  rw [e]
  funext r
  rw [Pi.add_apply,CharTwo.add_self_eq_zero,Pi.zero_apply]

theorem division (hj : j < min a d) :
    LinearMap.ker (traceMap a d j) = LinearMap.range (shift a d j) := by
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨f,rfl⟩
    exact trace_shift f
  · rw [finrank_range_of_inj shift_inj]
    have h := (traceMap a d j).finrank_range_add_finrank_ker
    rw [range_eq_top.mpr (trace_surj hj),finrank_top] at h
    have e : Fintype.card (Trace a d j) + Fintype.card (Box a d (j+1)) =
        Fintype.card (Box a d j) := by
      simp only [Trace,Box,Fintype.card_prod,Fintype.card_fin,← mul_assoc,← add_mul]
      congr 1
      have ha : a-j = (a-(j+1))+1 := by omega
      have hd : d-j = (d-(j+1))+1 := by omega
      rw [ha,hd,show a-(j+1)+1+(d-(j+1)+1)-1 = a-(j+1)+(d-(j+1))+1 by omega]
      ring
    rw [finrank_pi,finrank_pi,← e] at h
    rw [finrank_pi]
    omega

end
end Harborth.EvenGrid
end

/-! ### Quotient -/
section
namespace Harborth.EvenGrid
open Common Common.Cube Finset Module Polynomial Harborth.Lists.Positive.Filtration
noncomputable section
open scoped Classical
variable {k I J H : Type} [Field k] [Fintype I] [Fintype J] [Fintype H]
  {n t : ℕ}

def applyPoly (e : (I → k) →ₗ[k] (J → k)) : (I → k[X]) →ₗ[k] (J → k[X]) where
  toFun f j := ∑ i, (e (Pi.single i 1) j) • f i
  map_add' := by intros; funext j; simp [smul_add,sum_add_distrib]
  map_smul' := by
    intro c f
    funext j
    simp only [Pi.smul_apply,RingHom.id_apply,smul_sum]
    exact sum_congr rfl fun i _ => smul_comm _ _ _

omit [Fintype J] in
theorem apply_eval (e : (I → k) →ₗ[k] (J → k)) (f : I → k[X]) (z : k) :
    ev z (applyPoly e f) = e (ev z f) := by
  have h : ev z f = ∑ i, (f i).eval z • (Pi.single i 1 : I → k) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [h,map_sum]
  funext j
  simp only [applyPoly,LinearMap.coe_mk,AddHom.coe_mk,ev_apply,eval_finsetSum,eval_smul,
    map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun i _ => mul_comm _ _

omit [Fintype J] in
theorem apply_box (e : (I → k) →ₗ[k] (J → k)) {f : I → k[X]}
    (h : f ∈ Harborth.Lists.Positive.Filtration.box k I t) :
    applyPoly e f ∈ Harborth.Lists.Positive.Filtration.box k J t := by
  apply mem_box.mpr
  intro j
  rw [← mem_degreeLT]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem_degreeLT.mpr (mem_box.mp h i))

def atNodes (y : Fin n → k) (e : (I → k) →ₗ[k] (H → k)) :=
  LinearMap.pi fun c => e.comp (ev (y c))

theorem drop_ker {y : Fin n → k} (hy : Function.Injective y) (ht : t ≤ n)
    (U : Fin n → Submodule k (I → k)) (U' : Fin n → Submodule k (J → k))
    (s : (J → k) →ₗ[k] (I → k)) (e : (I → k) →ₗ[k] (H → k))
    (hs : Function.Injective s) (he : LinearMap.ker e = LinearMap.range s)
    (h : ∀ c v, s v ∈ U c → v ∈ U' c) :
    (finrank k (LinearMap.ker ((atNodes y e).domRestrict (space y U t))):ℤ) ≤ D y U' t := by
  obtain ⟨r,hr⟩ := s.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hs)
  let S := LinearMap.ker ((atNodes y e).domRestrict (space y U t))
  have back (f : S) (c : Fin n) : s (ev (y c) (applyPoly r f.val.val)) = ev (y c) f.val.val := by
    have g : ev (y c) f.val.val ∈ LinearMap.ker e := LinearMap.mem_ker.mpr
      (congrFun (LinearMap.mem_ker.mp f.property) c)
    rw [he] at g
    obtain ⟨v,hv⟩ := g
    rw [apply_eval,← hv,show r (s v) = v from LinearMap.congr_fun hr v]
  let φ : S →ₗ[k] space y U' t :=
    { toFun := fun f => ⟨applyPoly r f.val.val,mem_space.mpr
        ⟨apply_box _ (mem_space.mp f.val.property).1,fun c =>
          h c _ (by rw [back]; exact (mem_space.mp f.val.property).2 c)⟩⟩
      map_add' := by intros; apply Subtype.ext; exact map_add _ _ _
      map_smul' := by intros; apply Subtype.ext; exact map_smul _ _ _ }
  have inj : Function.Injective φ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    have z : applyPoly r f.val.val = 0 := congrArg Subtype.val hf
    apply Subtype.ext
    apply Subtype.ext
    refine box_zero_of_le hy (mem_space.mp f.val.property).1 (by simpa using ht) ?_
    intro i
    rw [← back f i,z,map_zero,map_zero]
  unfold D
  exact_mod_cast LinearMap.finrank_le_finrank_of_injective inj

end
end Harborth.EvenGrid
namespace Harborth.EvenGrid
open Common Common.Cube Module Harborth.Lists.Positive.Filtration
noncomputable section
variable {a d n t j : ℕ} (B : EvenGrid.Table a d n) (y : Fin n → K a d)

def imageA (j t : ℕ) :=
  LinearMap.range ((atNodes y (traceMap a d j)).domRestrict (space y (localA B j) t))
def imageB (j t : ℕ) :=
  LinearMap.range ((atNodes y (traceMap a d j)).domRestrict (space y (localB B j) t))

theorem rest (hy : Function.Injective y) (ht : t ≤ n) (hj : j < min a d) :
    dimA B y j t + dimB B y j t ≤
      (finrank (K a d) ↥(imageA B y j t ⊔ imageB B y j t):ℤ) +
      finrank (K a d) ↥(imageA B y j t ⊓ imageB B y j t) +
      (dimA B y (j+1) t + dimB B y (j+1) t) := by
  have a₁ := drop_ker hy ht (localA B j) (localA B (j+1))
    (shift a d j) (traceMap a d j) shift_inj (division hj) (fun _ _ h => shift_localA h)
  have b₁ := drop_ker hy ht (localB B j) (localB B (j+1))
    (shift a d j) (traceMap a d j) shift_inj (division hj) (fun _ _ h => shift_localB h)
  have a₂ := ((atNodes y (traceMap a d j)).domRestrict (space y (localA B j) t)).finrank_range_add_finrank_ker
  have b₂ := ((atNodes y (traceMap a d j)).domRestrict (space y (localB B j) t)).finrank_range_add_finrank_ker
  have e := Submodule.finrank_sup_add_finrank_inf_eq (imageA B y j t) (imageB B y j t)
  unfold imageA imageB at e ⊢
  unfold dimA dimB
  unfold D at a₁ b₁ ⊢
  omega

end
end Harborth.EvenGrid
end

/-! ### Unique -/
section
namespace Harborth.EvenGrid.TraceSystem
open Common Finset Module Polynomial Harborth.Lists.Positive.Filtration
noncomputable section
variable {k n t : ℕ} {Z : Type} [Field Z] [Algebra F Z] [CharP Z 2]
    (B : BipTable k (Fin n)) (l : A k → Z) (y : Fin n → Z) (b : Fin n)

abbrev Vec (k n t : ℕ) (Z : Type) [Field Z] := Coord k n t → Z[X]

theorem rigid {Z : Type} [Field Z] {l : A k → Z}
    (hl : Function.Injective l) {f g : Z[X]}
    (hf : f.degree < ↑(k-1)) (hg : g.degree < ↑(k-1))
    (h : ∀ i, f.eval (l i) = l i ^ (k-1) * g.eval (l i)) : g = 0 := by
  by_contra q
  have q' := (natDegree_lt_iff_degree_lt q).mpr hg
  have h' : f = X^(k-1) * g := by
    apply eq_of_degrees_lt_of_eval_index_eq univ hl.injOn
    · rw [card_univ,Fintype.card_fin]
      exact lt_of_lt_of_le hf (by norm_cast; omega)
    · rw [card_univ,Fintype.card_fin]
      apply (natDegree_lt_iff_degree_lt (mul_ne_zero (pow_ne_zero _ X_ne_zero) q)).mp
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) q,natDegree_X_pow]
      omega
    intro i _
    simpa using h i
  rw [h'] at hf
  have p := (natDegree_lt_iff_degree_lt (mul_ne_zero (pow_ne_zero _ X_ne_zero) q)).mpr hf
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) q,natDegree_X_pow] at p
  omega

theorem uniqueQ (hk : 2 ≤ k) (hl : Function.Injective l)
    {v : Vec k n t Z} (hv : v ∈ Qspace B l y b l t)
    (hz : ∀ i, v (.inl i) = 0) : v = 0 := by
  let z : Fin k := ⟨0,by omega⟩
  let m : Fin k := ⟨k-1,by omega⟩
  obtain ⟨hw,hu⟩ := mem_space.mp hv
  have h (i : Right k n t) (r : A k) :
      (v (.inr i)).eval (l r) = l r ^ i.1.val * (v (.inr (z,i.2))).eval (l r) := by
    simpa only [diff,ev_apply,hz,eval_zero,mul_zero,sum_const_zero,zero_add] using
      (mem_Q B l y b r _).mp (hu r) i
  have d (u : Fin (n-t)) : v (.inr (z,u)) = 0 :=
    rigid hl (mem_box.mp hw (.inr (m,u))) (mem_box.mp hw _) (h (m,u))
  funext i
  cases i with
  | inl i => exact hz i
  | inr i =>
    apply eq_of_degrees_lt_of_eval_index_eq univ hl.injOn
    · rw [card_univ,Fintype.card_fin]
      exact lt_of_lt_of_le (mem_box.mp hw _) (by norm_cast; omega)
    · rw [Pi.zero_apply,degree_zero]; exact WithBot.bot_lt_coe _
    intro r _
    rw [h i,d]
    simp

end
end Harborth.EvenGrid.TraceSystem
end

/-! ### QMoment -/
section
namespace Harborth.EvenGrid.TraceSystem
open Common Finset Module Polynomial Harborth.Lists.Positive.Filtration
noncomputable section
variable {k n t : ℕ} {Z : Type} [Field Z] [Algebra F Z] [CharP Z 2]
    (B : BipTable k (Fin n)) (l : A k → Z) (y : Fin n → Z) (b : Fin n)

abbrev First (v : Vec k n t Z) (r : A k) (i : Right k n t) :=
  ∑ j, coeff B l y b r i j * (v (.inl j)).eval (l r)

theorem relQ (v : Vec k n t Z) (hv : v ∈ Qspace B l y b l t)
    (r : A k) (i : Fin k) (g : Fin k) (hg : g.val = i.val+1) (e : Fin (n-t)) :
    First B l y b v r (g,e) + l r * First B l y b v r (i,e) =
      (v (.inr (g,e))).eval (l r) + l r * (v (.inr (i,e))).eval (l r) := by
  have h := (mem_Q B l y b r _).mp ((mem_space.mp hv).2 r)
  have w : diff B l y b r (ev (l r) v) (g,e) =
      l r * diff B l y b r (ev (l r) v) (i,e) := by
    rw [h (g,e),h (i,e)]
    simp only [hg,pow_succ]
    ring
  apply CharTwo.add_eq_zero.mp
  have eq := CharTwo.add_eq_zero.mpr w
  simp only [diff,mul_add,ev_apply] at eq
  unfold First
  exact Eq.trans (by ac_rfl) eq

theorem low_mu (hk : 0 < k) (hl : Function.Injective l) {f : Z[X]} (hf : f.degree < ↑(k-1))
    (i : ℕ) (hi : i ≤ k) : ∑ r, weight l r * l r ^ i * f.eval (l r) = 0 := by
  apply (scalar_test hl _ (h:=k-1) (by simp only [A,Fintype.card_fin]; omega)).mpr _
    i (by simp only [A,Fintype.card_fin]; omega)
  refine ⟨f,⟨hf,fun _ => rfl⟩,?_⟩
  intro g hg
  apply eq_of_degrees_lt_of_eval_index_eq univ hl.injOn
  · exact lt_of_lt_of_le hg.1 (by rw [card_univ,Fintype.card_fin];norm_cast;omega)
  · exact lt_of_lt_of_le hf (by rw [card_univ,Fintype.card_fin];norm_cast;omega)
  exact fun r _ => hg.2 r

theorem weightedQ (hl : Function.Injective l) (v : Vec k n t Z)
    (hv : v ∈ Qspace B l y b l t) (i : Fin k) (g : Fin k) (hg : g.val = i.val+1)
    (e : Fin (n-t)) (h : Fin k) :
    ∑ r, weight l r * l r ^ h.val *
      (First B l y b v r (g,e) + l r * First B l y b v r (i,e)) = 0 := by
  have m := mem_box.mp (mem_space.mp hv).1
  have h₁ := low_mu l (by omega) hl (m (.inr (g,e))) h.val h.isLt.le
  have h₂ := low_mu l (by omega) hl (m (.inr (i,e))) (h.val+1) h.isLt
  simp_rw [relQ B l y b v hv _ i g hg e]
  refine Eq.trans ?_ ((congrArg₂ (· + ·) h₁ h₂).trans (add_zero _))
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [pow_succ];ring

end
end Harborth.EvenGrid.TraceSystem
end

/-! ### QMatrix -/
section
namespace Harborth.EvenGrid.TraceSystem
open Common Finset Module Polynomial Matrix Harborth.Lists.Positive.Filtration
open Harborth.Detectors Harborth.Tournaments
noncomputable section
variable {k n t : ℕ} {Z : Type} [Field Z] [Algebra F Z] [CharP Z 2]
    (B : BipTable (k+2) (Fin n)) (l : A (k+2) → Z) (y : Fin n → Z) (b : Fin n)

def projectQ : Vec (k+2) n t Z →ₗ[Z] (Fin t × BoxIndex (k+2) → Z) where
  toFun f i := (f (.inl (i.2.1,i.1))).coeff i.2.2.val
  map_add' := by intros; funext i; simp
  map_smul' := by intros; funext i; simp

theorem injQ (hl : Function.Injective l) :
    Function.Injective ((projectQ (t:=t)).domRestrict (Qspace B l y b l t)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply Subtype.ext
  apply uniqueQ B l y b (by omega) hl v.property
  intro i
  let f : degreeLT Z (k+1) :=
    ⟨v.val (.inl i),mem_degreeLT.mpr (mem_box.mp (mem_space.mp v.property).1 _)⟩
  have h : f = 0 := by
    apply (degreeLTEquiv Z (k+1)).injective
    rw [map_zero]
    funext j
    exact congrFun hv (i.2,i.1,j)
  exact congrArg Subtype.val h

def test (v : Vec (k+2) n t Z) (i : Fin (n-t)) (h : BoxIndex (k+2)) :=
  ∑ r, weight l r * l r ^ h.1.val *
    (First B l y b v r (h.2.succ,i) + l r * First B l y b v r (h.2.castSucc,i))

theorem test_zero (hl : Function.Injective l) (v : Vec (k+2) n t Z)
    (hv : v ∈ Qspace B l y b l t) (i : Fin (n-t)) (h : BoxIndex (k+2)) :
    test B l y b v i h = 0 :=
  weightedQ B l y b hl v hv h.2.castSucc h.2.succ rfl i h.1

set_option maxHeartbeats 1200000 in
theorem test_mat (v : Vec (k+2) n t Z) (hv : v ∈ Qspace B l y b l t)
    (i : Fin (n-t)) (h : BoxIndex (k+2)) :
    test B l y b v i h = (mat y (fun c => (B.cells.block l b c)ᵀ) t (n-t)).mulVecLin
      (projectQ v) (i,h) := by
  have val (j : Left (k+2) t) (r : A (k+2)) :
      (v (.inl j)).eval (l r) =
        ∑ w : Fin (k+1), (v (.inl j)).coeff w.val * l r ^ w.val :=
    eval_eq_sum_degreeLTEquiv (mem_degreeLT.mpr (mem_box.mp (mem_space.mp hv).1 (.inl j))) (l r)
  simp only [test,First,coeff,val,mulVecLin_apply,mulVec,dotProduct,mat,of_apply,
    transpose_apply,BipTable.cells,Cells.block,phi,projectQ,LinearMap.coe_mk,AddHom.coe_mk,
    Fintype.sum_prod_type,sum_mul,mul_sum,← sum_add_distrib]
  conv_lhs =>
    enter [2,r]
    rw [sum_comm]
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro m _
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  conv_rhs => rw [sum_comm]
  conv_rhs =>
    enter [2,c]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro r _
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro s _
  simp only [Fin.val_succ,Fin.val_castSucc,pow_add,weight_eq,lagWt_eq_lagrangeWeight]
  ring

end
end Harborth.EvenGrid.TraceSystem
end

/-! ### QBound -/
section
namespace Harborth.EvenGrid.TraceSystem
open Common Finset Module Matrix Harborth.Lists.Positive.Filtration
noncomputable section
variable {k n t : ℕ} {Z : Type} [Field Z] [Algebra F Z] [CharP Z 2]

theorem boundQ (B : BipTable k (Fin n)) (l : A k → Z) (y : Fin n → Z) (b : Fin n)
    (hk : 2 ≤ k) (hl : Function.Injective l) (hy : Function.Injective y) (ht : t ≤ n) :
    (finrank Z (Qspace B l y b l t):ℤ) ≤ D y (dualGraphs (B.cells.block l b)) t := by
  obtain ⟨k,rfl⟩ : ∃ k', k = k'+2 := ⟨k-2,by omega⟩
  let M := fun c => (B.cells.block l b c)ᵀ
  let A := mat y M t (n-t)
  let e := projectQ.domRestrict (Qspace B l y b l t)
  have sub : LinearMap.range e ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext w
    exact (test_mat B l y b v.val v.property w.1 w.2).symm.trans
      (test_zero B l y b hl v.val v.property w.1 w.2)
  have hd := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj (injQ B l y b hl)] at hd
  change _ ≤ D y (fun i => graph (M i).mulVecLin) t
  rw [← rect_nullity y _ hy ht,matrix_nullity y M]
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank,finrank_pi,Fintype.card_prod,Fintype.card_fin] at h
  change _ ≤ _ - (A.rank:ℤ)
  refine le_trans (Int.ofNat_le.mpr hd) ?_
  rw [le_sub_iff_add_le,add_comm]
  exact_mod_cast le_of_eq h

theorem beforeQ (B : BipTable k (Fin n)) (l : A k → Z) (y : Fin n → Z) (b : Fin n)
    (x : A k → Z) (hg : ∀ i, y i ∈ ground l) (hx : AlgebraicIndependent F (Sum.elim x l))
    (hk : 2 ≤ k) (hl : Function.Injective l) (hy : Function.Injective y) (ht : t ≤ n) :
    (finrank Z (Qspace B l y b x t):ℤ) ≤ D y (dualGraphs (B.cells.block l b)) t :=
  le_trans (Int.ofNat_le.mpr (specializeQ B l y b x hg hx t)) (boundQ B l y b hk hl hy ht)

end
end Harborth.EvenGrid.TraceSystem
end
