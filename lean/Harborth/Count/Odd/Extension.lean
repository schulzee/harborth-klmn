import Harborth.Tables.Field
import Harborth.Count.Common.Path
import Harborth.Count.Common.Leading

/-!
# The count for an odd grid and an odd third part: Extension
Paper: Section `sec:count`, Proposition `prop:redfirst`.
Parts: Grid, Extension, Rank, Divide, Count, Hub, Vander. Last result: `distinguish`.
-/

/-! ### Grid -/
section
namespace Harborth.OddGrid
open Finset Module Harborth.Chains.Pencil
open Harborth.Common (F weight)
noncomputable section

abbrev O (a : ℕ) := Fin (2*a+1)
abbrev T (a h : ℕ) := O a ⊕ O h
abbrev Grid (a h : ℕ) := O a × O h
abbrev B1 (a h n : ℕ) := Strip.B1 F (2*a+1) (2*h+1) n
abbrev K (a h : ℕ) := FractionRing (MvPolynomial (T a h ⊕ T a h) F)
variable {a h n : ℕ}

def node (i : T a h ⊕ T a h) : K a h :=
  algebraMap (MvPolynomial _ F) (K a h) (MvPolynomial.X i)
def x (p : O a) : K a h := node (.inl (.inl p))
def y (q : O h) : K a h := node (.inl (.inr q))
def lam (t : T a h) : K a h := node (.inr t)

theorem independent (a h : ℕ) : AlgebraicIndependent F (node (a:=a) (h:=h)) := by
  let φ := IsScalarTower.toAlgHom F (MvPolynomial (T a h ⊕ T a h) F) (K a h)
  rw [show node (a:=a) (h:=h) = φ ∘ MvPolynomial.X from rfl]
  have inj : Function.Injective φ := IsFractionRing.injective _ _
  exact (MvPolynomial.algebraicIndependent_X _ _).map' inj

theorem xin : Function.Injective (x (a:=a) (h:=h)) :=
  (independent a h).injective.comp (Sum.inl_injective.comp Sum.inl_injective)
theorem yin : Function.Injective (y (a:=a) (h:=h)) :=
  (independent a h).injective.comp (Sum.inl_injective.comp Sum.inr_injective)
theorem lin : Function.Injective (lam (a:=a) (h:=h)) :=
  (independent a h).injective.comp Sum.inr_injective

def crossings (B : B1 a h n) : Finset (Grid a h × Grid a h) :=
  univ.filter fun z => z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2 ∧ B.bit (.inl z.1) (.inl z.2) = 1
def excess (B : B1 a h n) : ℤ := (crossings B).card - (a:ℤ)^2*h^2

abbrev Box (l m k : ℕ) := Fin l × Fin m × Fin k
def mask (B : B1 a h n) (v : Fin n) (p : O a) (q : O h) (t : T a h) :=
  algebraMap F (K a h) (B.bit (.inl (p,q)) (starC v t))

def test (B : B1 a h n) (v : Fin n) (l m L M : ℕ) :
    Matrix (Box L M (a+h+1)) (Box l m (a+h+1)) (K a h) :=
  Matrix.of fun g f => ∑ p : O a, ∑ q : O h, ∑ t : T a h,
    weight x p * weight y q * weight lam t * mask B v p q t *
    x p ^ (f.1.val+g.1.val) * y q ^ (f.2.1.val+g.2.1.val) *
    lam t ^ (f.2.2.val+g.2.2.val)

def zeroA (a h l m : ℕ) : Matrix (O a × Fin m) (Box l m (a+h+1)) (K a h) :=
  Matrix.of fun r f => if r.2 = f.2.1 then
    x r.1 ^ f.1.val * lam (.inl r.1) ^ f.2.2.val else 0
def zeroB (a h l m : ℕ) : Matrix (O h × Fin l) (Box l m (a+h+1)) (K a h) :=
  Matrix.of fun r f => if r.2 = f.1 then
    y r.1 ^ f.2.1.val * lam (.inr r.1) ^ f.2.2.val else 0

/-- Orthogonality to the constrained tests is membership in the row space
of the test constraints. This counts coefficients, not multipliers. -/
def QA (B : B1 a h n) (v : Fin n) (j : ℕ) :=
  LinearMap.ker (zeroA a h (a+1-j) (h-j)).mulVecLin ⊓
    (LinearMap.range (zeroB a h (a+j) (h+1+j)).transpose.mulVecLin).comap
    (test B v (a+1-j) (h-j) (a+j) (h+1+j)).mulVecLin

def QB (B : B1 a h n) (v : Fin n) (j : ℕ) :=
  LinearMap.ker (zeroB a h (a-j) (h+1-j)).mulVecLin ⊓
    (LinearMap.range (zeroA a h (a+1+j) (h+j)).transpose.mulVecLin).comap
    (test B v (a-j) (h+1-j) (a+1+j) (h+j)).mulVecLin

def qA (B : B1 a h n) (v : Fin n) (j : ℕ) := finrank (K a h) (QA B v j)
def qB (B : B1 a h n) (v : Fin n) (j : ℕ) := finrank (K a h) (QB B v j)
def r (B : B1 a h n) (v : Fin n) (j : ℕ) := qA B v j + qB B v j
def b0 (B : B1 a h n) (v : Fin n) : ℤ := qB B v 0 - (a:ℤ)^2

def price (B : B1 a h n) (v : Fin n) :=
  b0 B v + ∑ i ∈ range (min a h), (r B v (i+1) : ℤ)

end
end Harborth.OddGrid
end

/-! ### Extension -/
section
namespace Harborth.OddGrid
open Matrix Module LinearMap
noncomputable section
variable {k L I J R T : Type} [Field k] [Field L]
  [Fintype I] [Fintype J] [Fintype R] [Fintype T]
  (A : Matrix R I k) (M : Matrix J I k) (C : Matrix J T k)

def coeffs := ker A.mulVecLin ⊓ (LinearMap.range C.mulVecLin).comap M.mulVecLin

omit [Fintype J] [Fintype R] in
theorem multiplier_kernel :
    finrank k (ker (fromBlocks M C A 0).mulVecLin) =
      finrank k (coeffs A M C) + finrank k (ker C.mulVecLin) := by
  let B := ker (fromBlocks M C A 0).mulVecLin
  have eqn (x : I ⊕ T → k) : x ∈ B ↔
      M *ᵥ (x ∘ Sum.inl) + C *ᵥ (x ∘ Sum.inr) = 0 ∧ A *ᵥ (x ∘ Sum.inl) = 0 := by
    simp only [B,mem_ker,mulVecLin_apply,fromBlocks_mulVec,zero_mulVec,add_zero]
    constructor
    · intro h
      exact ⟨funext fun i => congrFun h (.inl i),funext fun j => congrFun h (.inr j)⟩
    · rintro ⟨h,g⟩
      funext i
      cases i <;> simp [h,g]
  let f : B →ₗ[k] (I → k) :=
    { toFun := fun x => x.val ∘ Sum.inl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have ran : LinearMap.range f = coeffs A M C := by
    apply Submodule.ext
    intro y
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨h,g⟩ := (eqn _).mp x.property
      refine ⟨g, -(x.val ∘ Sum.inr), ?_⟩
      rw [_root_.map_neg]
      exact (eq_neg_of_add_eq_zero_left h).symm
    · rintro ⟨h,z,g⟩
      refine ⟨⟨Sum.elim y (-z), (eqn _).mpr ⟨?_,h⟩⟩,rfl⟩
      change M *ᵥ y + C *ᵥ (-z) = 0
      rw [mulVec_neg,show C *ᵥ z = M *ᵥ y from g,add_neg_cancel]
  let γ : ker f →ₗ[k] (T → k) :=
    { toFun := fun x => x.val.val ∘ Sum.inr
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have ht : Function.Injective γ := by
    intro x y hx
    apply Subtype.ext; apply Subtype.ext
    funext i
    cases i with
    | inl i => exact congrFun ((mem_ker.mp x.property).trans (mem_ker.mp y.property).symm) i
    | inr i => exact congrFun hx i
  have rt : LinearMap.range γ = ker C.mulVecLin := by
    apply Submodule.ext
    intro y
    constructor
    · rintro ⟨x,rfl⟩
      have h := ((eqn _).mp x.val.property).1
      have z : x.val.val ∘ Sum.inl = 0 := mem_ker.mp x.property
      rw [z,mulVec_zero,zero_add] at h
      exact h
    · intro h
      have b : Sum.elim (0 : I → k) y ∈ B := by
        apply (eqn _).mpr
        change M *ᵥ (0:I → k) + C *ᵥ y = 0 ∧ A *ᵥ (0:I → k) = 0
        rw [mulVec_zero,zero_add,mulVec_zero]
        exact ⟨h,rfl⟩
      exact ⟨⟨⟨_,b⟩,mem_ker.mpr rfl⟩,rfl⟩
  rw [← ran,← rt,finrank_range_of_inj ht,f.finrank_range_add_finrank_ker]

theorem extend_coeffs (φ : k →+* L) :
    finrank L (coeffs (A.map φ) (M.map φ) (C.map φ)) = finrank k (coeffs A M C) := by
  have e : (fromBlocks M C A 0).map φ = fromBlocks (M.map φ) (C.map φ) (A.map φ) 0 := by
    ext i j
    cases i <;> cases j <;> simp
  have h := Common.extend_nullity φ (fromBlocks M C A 0)
  rw [e,multiplier_kernel,multiplier_kernel,Common.extend_nullity] at h
  exact Nat.add_right_cancel h

end
end Harborth.OddGrid
end

/-! ### Rank -/
section
namespace Harborth.OddGrid
open Finset Module LinearMap Harborth.Detectors
open Harborth.Common (weight)
open Harborth.Common.Ordered (weight_nonzero)
noncomputable section
variable {a h n : ℕ}

abbrev Poly (a h : ℕ) := MvPolynomial (Fin 4) (K a h)
abbrev Values (B : B1 a h n) := (↥(crossings B) → K a h) × (↥(crossings B) → K a h)

def atPair (p q : Grid a h) : Poly a h →ₗ[K a h] K a h :=
  (MvPolynomial.aeval ![x p.1, y p.2, x q.1, y q.2]).toLinearMap

variable (B : B1 a h n)
def ordered : Poly a h →ₗ[K a h] Values B :=
  (LinearMap.pi fun z : ↥(crossings B) => atPair z.val.1 z.val.2).prod
    (LinearMap.pi fun z : ↥(crossings B) => atPair z.val.2 z.val.1)

def scale (z : Grid a h × Grid a h) : K a h :=
  weight x z.1.1 * weight x z.2.1 * weight y z.1.2 * weight y z.2.2 *
    (x z.1.1 + x z.2.1) * (y z.1.2 + y z.2.2)

theorem scale_nonzero (z : ↥(crossings B)) : scale z.val ≠ 0 := by
  obtain ⟨r,g,_⟩ := (mem_filter.mp z.property).2
  unfold scale
  simp only [ne_eq,mul_eq_zero,weight_nonzero xin,weight_nonzero yin,CharTwo.add_eq_zero,
    xin.eq_iff,yin.eq_iff,ne_of_lt r,g,false_or,not_false_eq_true]

def pairing : Values B →ₗ[K a h] Values B →ₗ[K a h] K a h :=
  LinearMap.mk₂ _ (fun f g => ∑ z : ↥(crossings B), scale z.val * (f.1 z * g.2 z + f.2 z * g.1 z))
    (by intros; simp [add_mul,mul_add,sum_add_distrib]; ring)
    (by intros; simp [mul_sum]; apply sum_congr rfl; intros; ring)
    (by intros; simp [mul_add,sum_add_distrib]; ring)
    (by intros; simp [mul_sum]; apply sum_congr rfl; intros; ring)

theorem nondegenerate (f : Values B) (hf : ∀ g, pairing B f g = 0) : f = 0 := by
  classical
  apply Prod.ext
  · funext z
    simpa [pairing,Pi.single_apply,scale_nonzero B] using hf (0,Pi.single z 1)
  · funext z
    simpa [pairing,Pi.single_apply,scale_nonzero B] using hf (Pi.single z 1,0)

variable {W : Type} [AddCommGroup W] [Module (K a h) W] [FiniteDimensional (K a h) W]
variable (E : W →ₗ[K a h] Values B)
variable {U : Type} [AddCommGroup U] [Module (K a h) U]
variable (P : W →ₗ[K a h] U) (L : U →ₗ[K a h] W →ₗ[K a h] K a h)

end
end Harborth.OddGrid
end

/-! ### Divide -/
section
namespace Harborth.OddGrid
open MvPolynomial
noncomputable section
variable {a h n : ℕ}

def flip : Fin 4 → Fin 4 := ![2,3,0,1]
def rev (f : Poly a h) : Poly a h := rename flip f
def wz : Poly a h := (X 0 + X 2)*(X 1 + X 3)

theorem rev_rev (f : Poly a h) : rev (rev f) = f := by
  have idf : flip ∘ flip = id := by decide
  rw [rev,rev,rename_rename,idf,rename_id_apply]

theorem rev_wz : rev (wz (a:=a) (h:=h)) = wz := by
  simp [rev,wz,rename_X,flip,add_comm]

theorem rev_at (f : Poly a h) (p q : Grid a h) : atPair p q (rev f) = atPair q p f := by
  have eq : ![x p.1, y p.2, x q.1, y q.2] ∘ flip =
      (![x q.1, y q.2, x p.1, y p.2] : Fin 4 → K a h) := by
    funext i; fin_cases i <;> rfl
  simp only [atPair,AlgHom.toLinearMap_apply,rev,aeval_rename,eq]

theorem wz_degree : 0 < totalDegree (wz (a:=a) (h:=h)) := by
  by_contra! e
  have eq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero e)
  have t := congrArg (aeval (![1,1,0,0] : Fin 4 → K a h)) eq
  have u := congrArg (aeval (![0,0,0,0] : Fin 4 → K a h)) eq
  simp [wz] at t u
  exact one_ne_zero (t.trans u.symm)

theorem wz_ne : (wz : Poly a h) ≠ 0 := by
  intro e
  have h := wz_degree (a:=a) (h:=h)
  simp [e] at h

variable (B : B1 a h n)

theorem wz_at (p q : Grid a h) (hr : p.1 ≠ q.1) (hc : p.2 ≠ q.2) :
    atPair p q wz ≠ 0 := by
  simp [atPair,wz,CharTwo.add_eq_zero,xin.eq_iff,yin.eq_iff,hr,hc]

theorem preserve (f : Poly a h) (hz : ordered B (wz * f) = 0) : ordered B f = 0 := by
  apply Prod.ext
  · funext z
    obtain ⟨r,g,_⟩ := (Finset.mem_filter.mp z.property).2
    have e : atPair z.val.1 z.val.2 (wz*f) = 0 := congrFun (congrArg Prod.fst hz) z
    rw [atPair,AlgHom.toLinearMap_apply,map_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (wz_at _ _ (ne_of_lt r) g)
  · funext z
    obtain ⟨r,g,_⟩ := (Finset.mem_filter.mp z.property).2
    have e : atPair z.val.2 z.val.1 (wz*f) = 0 := congrFun (congrArg Prod.snd hz) z
    rw [atPair,AlgHom.toLinearMap_apply,map_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (wz_at _ _ (ne_of_gt r) g.symm)

variable (S : Poly a h → Prop)
def Closed : Prop := ∀ f : Poly a h, S f → rev f = f → ordered B f = 0 →
    ∃ g : Poly a h, f = wz*g ∧ S g

theorem descent (c : Closed B S) (f : Poly a h) (hf : S f) (hr : rev f = f)
    (hz : ordered B f = 0) : f = 0 := by
  induction f using WellFounded.induction (measure (fun f : Poly a h => f.totalDegree)).wf with
  | h f ih =>
    obtain ⟨g,rfl,hg⟩ := c f hf hr hz
    by_cases z : g = 0
    · rw [z,mul_zero]
    have small : g.totalDegree < (wz*g).totalDegree := by
      rw [totalDegree_mul_of_isDomain wz_ne z]
      exact Nat.lt_add_of_pos_left wz_degree
    have symm : rev g = g := by
      apply mul_left_cancel₀ wz_ne
      rw [show rev (wz*g) = wz * rev g by rw [rev,map_mul,← rev,rev_wz]; rfl] at hr
      exact hr
    rw [ih g small hg symm (preserve B g hz),mul_zero]

end
end Harborth.OddGrid
end

/-! ### Count -/
section
namespace Harborth.OddGrid
open Finset Module LinearMap
noncomputable section
variable {a h n : ℕ} (B : B1 a h n)

def Entry (S : Poly a h → Prop) (f : Poly a h) : Prop :=
  ∃ g : Poly a h, f = wz*g ∧ S g

theorem entry_zero (S : Poly a h → Prop) (c : Closed B S)
    (f : Poly a h) (ent : Entry S f) (hr : rev f = f) (hz : ordered B f = 0) : f = 0 := by
  obtain ⟨g,rfl,hg⟩ := ent
  have symm : rev g = g := by
    apply mul_left_cancel₀ wz_ne
    rw [show rev (wz*g) = wz * rev g by rw [rev,map_mul,← rev,rev_wz]; rfl] at hr
    exact hr
  rw [descent B S c g hg symm (preserve B g hz),mul_zero]

theorem ordered_rev (f : Poly a h) (hz : ordered B f = 0) : ordered B (rev f) = 0 := by
  apply Prod.ext
  · funext z
    exact (rev_at f z.val.1 z.val.2).trans (congrFun (congrArg Prod.snd hz) z)
  · funext z
    exact (rev_at f z.val.2 z.val.1).trans (congrFun (congrArg Prod.fst hz) z)

variable {W U : Type} [AddCommGroup W] [Module (K a h) W] [AddCommGroup U] [Module (K a h) U]
variable (D : W →ₗ[K a h] Poly a h)

variable [FiniteDimensional (K a h) W]
variable (v : Fin n) (P : W →ₗ[K a h] U) (L : U →ₗ[K a h] W →ₗ[K a h] K a h)

variable {m : ℕ → ℕ} {N : ℕ}

end
end Harborth.OddGrid
end

/-! ### Hub -/
section
namespace Harborth.OddGrid
open Finset Harborth.Upper Harborth.Chains Harborth.Chains.Pencil Harborth.Cycles
open Harborth.Common (F)
noncomputable section
variable {l m n a h : ℕ} (v : Fin n)

def vertex : Vertex l m 1 → Vertex l m n := Sum.map id (Sum.map id (fun _ => v))
def embed : Edge l m 1 → Edge l m n
  | .inl x => .inl x
  | .inr (.inl (j,_)) => .inr (.inl (j,v))
  | .inr (.inr (_,i)) => .inr (.inr (v,i))

theorem vertex_inj : Function.Injective (vertex (l:=l) (m:=m) v) :=
  Function.Injective.sumMap Function.injective_id
    (Function.Injective.sumMap Function.injective_id (fun _ _ _ => Subsingleton.elim ..))

theorem embed_inj : Function.Injective (embed (l:=l) (m:=m) v) := by
  rintro (⟨i,j⟩ | (⟨j,t⟩ | ⟨t,i⟩)) (⟨p,q⟩ | (⟨q,u⟩ | ⟨u,p⟩)) <;>
    simp [embed,Subsingleton.elim (α:=Fin 1) _ 0]

theorem embed_ends (e : Edge l m 1) : ends (embed v e) =
    (vertex v (PL.first e),vertex v (PL.lastV e)) := by
  rcases e with ⟨i,j⟩ | (⟨j,t⟩ | ⟨t,i⟩) <;> rfl

theorem separate (e f : Edge l m 1) :
    Independent (embed v e) (embed v f) ↔ Independent e f := by
  simp only [Independent,embed_ends,(vertex_inj v).eq_iff,PL.first,PL.lastV,ne_eq]

def extend (x : Edge l m 1 → F) (e : Edge l m n) := ∑ g, if embed v g = e then x g else 0

theorem extend_sum (x : Edge l m 1 → F) (f : Edge l m n → F) :
    ∑ e, OddGrid.extend v x e * f e = ∑ g, x g * f (embed v g) := by
  simp only [OddGrid.extend,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem extend_cycle (x : Edge l m 1 → F) (hx : cycle PL.first PL.lastV x) :
    cycle PL.first PL.lastV (OddGrid.extend v x) := by
  intro w
  have eq (s : Edge l m n → Vertex l m n) :
      ∑ e, (if s e = w then OddGrid.extend v x e else 0) =
      ∑ g, (if s (embed v g) = w then x g else 0) := by
    simpa only [mul_ite,mul_one,mul_zero] using extend_sum v x (fun e => if s e = w then 1 else 0)
  rw [eq,eq]
  by_cases hm : ∃ u, vertex (l:=l) (m:=m) v u = w
  · obtain ⟨u,rfl⟩ := hm
    simpa only [PL.first,PL.lastV,embed_ends,(vertex_inj v).eq_iff] using hx u
  push Not at hm
  simp only [PL.first,PL.lastV,embed_ends,if_neg (hm _),sum_const_zero,zero_add]

def hub (B : Strip.B1 F l m n) : Strip.B1 F l m 1 where
  bit e f := B.bit (embed v e) (embed v f)
  diag _ := B.diag _
  adj e f ne ns := B.adj _ _ ((embed_inj v).ne ne) (mt (separate v e f).mp ns)
  disjoint e f sep := B.disjoint _ _ ((separate v e f).mpr sep)
  products := by
    intro x y hx hy
    have p := B.products _ _ (extend_cycle v x hx) (extend_cycle v y hy)
    simp only [mul_assoc,← mul_sum,extend_sum] at p
    simpa only [mul_assoc,← mul_sum] using p

variable (B : B1 a h n)

theorem test_hub (l m L M : ℕ) : test (hub v B) 0 l m L M = test B v l m L M := by
  have z (p : O a) (q : O h) (t : T a h) : mask (hub v B) 0 p q t = mask B v p q t := by
    cases t <;> rfl
  simp only [test,z]

theorem price_hub : price (hub v B) 0 = price B v := by
  have e : test (hub v B) 0 = test B v := by funext l m L M; exact test_hub v B l m L M
  have a1 (j : ℕ) : QA (hub v B) 0 j = QA B v j := by rw [QA,e,QA]
  have b1 (j : ℕ) : QB (hub v B) 0 j = QB B v j := by rw [QB,e,QB]
  have a2 (j : ℕ) : qA (hub v B) 0 j = qA B v j := by unfold qA; rw [a1]
  have b2 (j : ℕ) : qB (hub v B) 0 j = qB B v j := by unfold qB; rw [b1]
  simp only [price,r,b0,a2,b2]

end
end Harborth.OddGrid
end

/-! ### Vander -/
section
namespace Harborth.OddGrid.Mixed
open Common (F specialize_rank)
open Finset Matrix Module LinearMap
noncomputable section
variable {a d n k : ℕ}

/-- Independent labels and nodes distinguish every row with three label powers. -/
theorem distinguish_any {m : ℕ} (hm : m ≤ 2*n+1) (hn : 0 < n) (hk : 3 ≤ k) (t : Fin m → T a d) (ht : Function.Injective t)
    (f : Fin m → K a d)
    (hz : ∀ i : Fin n, ∀ b : Fin k,
      ∑ p, node (.inl (t p)) ^ i.val * lam (t p) ^ b.val * f p = 0) : f = 0 := by
  let x := fun p => node (a:=a) (h:=d) (.inl (t p))
  have hx : Function.Injective x :=
    (independent a d).injective.comp (Sum.inl_injective.comp ht)
  let R := MvPolynomial (T a d ⊕ T a d) F
  let M : Matrix (Fin n × Fin k) (Fin m) R :=
    Matrix.of fun v p => MvPolynomial.X (.inl (t p)) ^ v.1.val *
      MvPolynomial.X (.inr (t p)) ^ v.2.val
  let v : T a d ⊕ T a d → K a d := Sum.elim
    (fun t => node (.inl t)) (fun t => node (.inl t) ^ n)
  let φ := (MvPolynomial.aeval (R:=F) v).toRingHom
  let ψ := algebraMap R (K a d)
  have inj : Function.Injective (M.map φ).mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hx
    intro j
    obtain ⟨i,b,h⟩ : ∃ i : Fin n, ∃ b : Fin k, j.val = i.val + n*b.val := by
      by_cases g : j.val < n
      · exact ⟨⟨j.val,g⟩,⟨0,by omega⟩,by simp⟩
      by_cases g2 : j.val < 2*n
      · exact ⟨⟨j.val-n,by omega⟩,⟨1,by omega⟩,by simp; omega⟩
      exact ⟨⟨0,by omega⟩,⟨2,by omega⟩,by simp; omega⟩
    have z := congrFun hy (i,b)
    simp only [mulVecLin_apply,mulVec,dotProduct,map_apply,M,of_apply,φ,
      AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_mul,map_pow,MvPolynomial.aeval_X,v,
      Sum.elim_inl,Sum.elim_inr,Pi.zero_apply] at z
    rw [h,← z]
    apply sum_congr rfl
    intro p _
    rw [pow_add,pow_mul,mul_comm (y p)]
  have cmp := specialize_rank ψ (IsFractionRing.injective R (K a d)) φ M
  rw [Matrix.rank,finrank_range_of_inj inj,finrank_pi,Matrix.rank] at cmp
  have dim := (M.map ψ).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at dim
  have ker0 : LinearMap.ker (M.map ψ).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  apply (LinearMap.ker_eq_bot.mp ker0)
  rw [_root_.map_zero]
  funext w
  simp only [mulVecLin_apply,mulVec,dotProduct,map_apply,M,of_apply,ψ,
    _root_.map_mul,_root_.map_pow,Pi.zero_apply]
  exact hz w.1 w.2

theorem distinguish (hn : 0 < n) (hk : 3 ≤ k) (t : O n → T a d) (ht : Function.Injective t)
    (f : O n → K a d)
    (hz : ∀ i : Fin n, ∀ b : Fin k,
      ∑ p, node (.inl (t p)) ^ i.val * lam (t p) ^ b.val * f p = 0) : f = 0 :=
  distinguish_any (m:=2*n+1) le_rfl hn hk t ht f hz

end
end Harborth.OddGrid.Mixed
end
