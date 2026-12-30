import Harborth.Tables.Cycles
import Harborth.Tables.Field
import Harborth.Count.Lists.Lists
import Harborth.Count.Common.Path
import Harborth.Count.Common.Leading

/-!
# The count for an even grid: Restrict
Paper: Section `sec:count`, Proposition `prop:redfirst`.
Parts: Restrict, Mirror, Vander, Block, Level. Last result: `level_zero`.
-/

/-! ### Restrict -/
section
namespace Harborth.EvenGrid
open Finset Harborth.Chains Harborth.Chains.Pencil Harborth.Upper Harborth.Cycles
open Common (A T E F)
noncomputable section
variable {l m n a d : ℕ}

section
variable {ι : Type} [Fintype ι] (e : ι → Edge l m n)

def pad (x : ι → F) (j : Edge l m n) : F := ∑ i, if e i = j then x i else 0

theorem pad_sum (x : ι → F) (f : Edge l m n → F) :
    ∑ j, pad e x j * f j = ∑ i, x i * f (e i) := by
  simp only [pad,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

def Closed (x : ι → F) : Prop :=
  ∀ f : Vertex l m n → F, ∑ i, x i * (f (PL.first (e i)) + f (PL.lastV (e i))) = 0

theorem pad_cycle {x : ι → F} (hx : Closed e x) : cycle PL.first PL.lastV (pad e x) := by
  intro v
  have h := hx (fun t => if t = v then 1 else 0)
  rw [← pad_sum e x (fun j => (if PL.first j = v then 1 else 0) +
    (if PL.lastV j = v then 1 else 0))] at h
  simpa [mul_add,mul_ite,sum_add_distrib] using h

theorem products (B : Strip.B1 F l m n) {x y : ι → F} (hx : Closed e x) (hy : Closed e y) :
    ∑ i, ∑ j, x i * y j * B.bit (e i) (e j) = 0 := by
  have h := B.products _ _ (pad_cycle e hx) (pad_cycle e hy)
  have bits : ∀ z : F, ZMod.castHom (dvd_refl 2) F z = z := by
    intro z
    rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide) z with g|g <;> simp [g]
  simp_rw [bits,mul_assoc,← mul_sum,pad_sum] at h
  simpa only [mul_assoc,mul_sum] using h
end

abbrev Table (a d n : ℕ) := Strip.B1 F (2*a) (2*d) n
variable (b : Fin n)
def embed : E a d → Edge (2*a) (2*d) n := Sum.elim Sum.inl (starC b)
def place : Common.V a d → Vertex (2*a) (2*d) n
  | none => .inr (.inr b)
  | some (.inl i) => .inl i
  | some (.inr j) => .inr (.inl j)

theorem embed_inj : Function.Injective (embed (a:=a) (d:=d) b) := by
  rintro (x|i|j) (y|r|s) <;> simp [embed,starC]

theorem embed_sep (i j : E a d) :
    Independent (embed b i) (embed b j) ↔ Disjoint (Common.ends i) (Common.ends j) := by
  rcases i with x|r|s <;> rcases j with y|p|q <;>
    simp [embed,starC,Independent,ends,Common.ends,Finset.disjoint_left,ne_comm]

theorem embed_closed {x : E a d → F} (hx : Common.boundary x = 0) : Closed (embed b) x := by
  intro f
  have eq (i : E a d) : f (PL.first (embed b i)) + f (PL.lastV (embed b i)) =
      ∑ v ∈ Common.ends i, f (place b v) := by
    rcases i with y|r|s <;> simp [embed,starC,PL.first,PL.lastV,ends,Common.ends,place,add_comm]
  have wide (i : E a d) : ∑ v ∈ Common.ends i, x i * f (place b v) =
      ∑ v, if v ∈ Common.ends i then x i * f (place b v) else 0 := by
    rw [← sum_filter]; simp
  simp_rw [eq,mul_sum,wide]
  rw [sum_comm]
  apply sum_eq_zero
  intro v _
  simpa only [Common.boundary,sum_mul,ite_mul,Pi.zero_apply,zero_mul] using congrArg (· * f (place b v)) (congrFun hx v)

def grid (B : EvenGrid.Table a d n) : Common.B1 a d where
  R i j := B.bit (embed b i) (embed b j)
  diag _ := B.diag _
  incident i j h g := B.adj _ _ ((embed_inj b).ne h) (mt (embed_sep b i j).mp g)
  separate i j g := B.disjoint _ _ ((embed_sep b i j).mpr g)
  cycles _ _ hx hy := products _ B (embed_closed b hx) (embed_closed b hy)

end
end Harborth.EvenGrid
end

/-! ### Mirror -/
section
namespace Harborth.EvenGrid
open Harborth.Lists.Positive.Filtration Harborth.Detectors Module Polynomial Finset
open scoped Matrix
noncomputable section
variable {k α : Type} [Field k] [Fintype α] {n t : ℕ}
variable (y : Fin n → k) (X : Fin n → Matrix α α k)

def coeffs (k α : Type) [Field k] (t : ℕ) : box k α t ≃ₗ[k] (Fin t × α → k) where
  toFun p i := (p.val i.2).coeff i.1.val
  invFun f := ⟨fun a => ((degreeLTEquiv k t).symm (fun i => f (i,a))).val,
    mem_box.mpr fun a => mem_degreeLT.mp (Subtype.property _)⟩
  map_add' := by intros; funext i; simp
  map_smul' := by intros; funext i; simp
  left_inv p := by
    apply Subtype.ext
    funext a
    exact congrArg Subtype.val ((degreeLTEquiv k t).symm_apply_apply
      ⟨p.val a,mem_degreeLT.mpr (mem_box.mp p.property a)⟩)
  right_inv f := by
    funext i
    exact congrFun ((degreeLTEquiv k t).apply_symm_apply (fun u => f (u,i.2))) i.1

def mat (q J : ℕ) : Matrix (Fin J × α) (Fin q × α) k :=
  Matrix.of fun v u => ∑ i, lagrangeWeight y i * y i ^ (v.1.val + u.1.val) * X i v.2 u.2

omit [Fintype α] in
theorem mirror (q J : ℕ) :
    mat y (fun i => (X i)ᵀ) J q = (mat y X q J)ᵀ := by
  ext a b
  simp only [mat,Matrix.of_apply,Matrix.transpose_apply,add_comm]

theorem expand (q J : ℕ) (p : box k α q) (v : Fin J × α) :
    (mat y X q J).mulVecLin (coeffs k α q p) v =
      moments y (fun i => (X i).mulVecLin) q J p v.1 v.2 := by
  have evp (i : Fin n) (a : α) :
      ev (y i) p.val a = ∑ h : Fin q, coeffs k α q p (h,a) * y i ^ h.val :=
    eval_eq_sum_degreeLTEquiv (mem_degreeLT.mpr (mem_box.mp p.property a)) (y i)
  simp only [mat,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.of_apply,
    moments,LinearMap.coe_mk,AddHom.coe_mk,evp,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [pow_add]; ring

theorem matrix_nullity (q J : ℕ) :
    nullity y (fun i => (X i).mulVecLin) q J =
      (q:ℤ)*Fintype.card α - (mat y X q J).rank := by
  let e := coeffs k α q
  let M := (mat y X q J).mulVecLin
  have eq : LinearMap.ker (moments y (fun i => (X i).mulVecLin) q J) =
      (LinearMap.ker M).comap e.toLinearMap := by
    ext p
    simp only [Submodule.mem_comap,LinearMap.mem_ker,funext_iff,Prod.forall,Pi.zero_apply]
    simp only [M,e,LinearEquiv.coe_coe,expand]
  unfold nullity
  rw [eq,(Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq,
    Submodule.map_comap_eq_of_surjective e.surjective]
  have h := LinearMap.finrank_range_add_finrank_ker M
  rw [finrank_pi,Fintype.card_prod,Fintype.card_fin] at h
  zify at h
  change (finrank k (LinearMap.ker M):ℤ) = _ - (finrank k (LinearMap.range M):ℤ)
  omega

end
end Harborth.EvenGrid
end

/-! ### Vander -/
section
namespace Harborth.EvenGrid
open Common Finset Matrix Module LinearMap
noncomputable section
variable {a d n k : ℕ}

/-- Independent labels and nodes distinguish every row with two label powers. -/
theorem distinguish (hk : 2 ≤ k) (t : A n → T a d) (ht : Function.Injective t)
    (f : A n → K a d)
    (hz : ∀ i : Fin n, ∀ b : Fin k,
      ∑ p, node (.inl (t p)) ^ i.val * lam (t p) ^ b.val * f p = 0) : f = 0 := by
  let x := fun p => node (a:=a) (d:=d) (.inl (t p))
  have hx : Function.Injective x :=
    (independent_nodes a d).injective.comp (Sum.inl_injective.comp ht)
  let R := MvPolynomial (T a d ⊕ T a d) F
  let M : Matrix (Fin n × Fin k) (A n) R :=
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
      exact ⟨⟨j.val-n,by omega⟩,⟨1,by omega⟩,by simp; omega⟩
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

end
end Harborth.EvenGrid
end

/-! ### Block -/
section
namespace Harborth.EvenGrid
open Matrix Module LinearMap
noncomputable section
variable {k I J L : Type} [Field k] [Fintype I] [Fintype J] [Fintype L]
    (S : Matrix I I k) (P : Matrix I J k) (Q : Matrix I L k)

def auxSpace : Submodule k (I → k) :=
  ker Pᵀ.mulVecLin ⊓ (LinearMap.range Q.mulVecLin).comap S.mulVecLin

omit [Fintype J] in
theorem block_dim (hq : Function.Injective Q.mulVecLin) :
    finrank k (ker (fromBlocks S Q Pᵀ 0).mulVecLin) = finrank k (auxSpace S P Q) := by
  let B := ker (fromBlocks S Q Pᵀ 0).mulVecLin
  have eqn (x : I ⊕ L → k) : x ∈ B ↔
      S *ᵥ (x ∘ Sum.inl) + Q *ᵥ (x ∘ Sum.inr) = 0 ∧ Pᵀ *ᵥ (x ∘ Sum.inl) = 0 := by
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
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    change x.val ∘ Sum.inl = 0 at hx
    have h := ((eqn _).mp x.property).1
    rw [hx,mulVec_zero,zero_add] at h
    have hr : x.val ∘ Sum.inr = 0 := hq (by rw [_root_.map_zero]; exact h)
    apply Subtype.ext
    funext i
    cases i with
    | inl i => exact congrFun hx i
    | inr i => exact congrFun hr i
  have ran : LinearMap.range f = auxSpace S P Q := by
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
      change S *ᵥ y + Q *ᵥ (-z) = 0
      rw [mulVec_neg,show Q *ᵥ z = S *ᵥ y from g,add_neg_cancel]
  rw [← ran, finrank_range_of_inj inj]

theorem block_symmetry (hs : Sᵀ = S) (hc : Fintype.card J = Fintype.card L)
    (hp : Function.Injective P.mulVecLin) (hq : Function.Injective Q.mulVecLin) :
    finrank k (auxSpace S P Q) = finrank k (auxSpace S Q P) := by
  rw [← block_dim S P Q hq,← block_dim S Q P hp]
  have h := (fromBlocks S Q Pᵀ 0).mulVecLin.finrank_range_add_finrank_ker
  have g := (fromBlocks S Q Pᵀ 0)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank,finrank_pi,Fintype.card_sum] at h g
  rw [rank_transpose,fromBlocks_transpose,transpose_transpose,transpose_zero,hs,hc] at g
  omega

end
end Harborth.EvenGrid
end

/-! ### Level -/
section
namespace Harborth.EvenGrid
open Matrix Module LinearMap Common Finset
noncomputable section
variable {a d : ℕ}

theorem rhsA_inj (h : 2 ≤ a+d) : Function.Injective (rhsA a d 0).mulVecLin := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  suffices hh : ∀ i : Fin a, (fun q => f (i,q)) = 0 by
    funext p
    exact congrFun (hh p.1) p.2
  intro i
  apply distinguish (n:=d) h Sum.inr Sum.inr_injective
  intro j b
  have z := congrFun hf (i,j,b)
  simp only [mulVecLin_apply,mulVec,dotProduct,rhsA,of_apply,
    Fintype.sum_prod_type,ite_mul,zero_mul,Pi.zero_apply] at z
  rw [sum_comm] at z
  simpa [u] using z

theorem rhsB_inj (h : 2 ≤ a+d) : Function.Injective (rhsB a d 0).mulVecLin := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  suffices hh : ∀ j : Fin d, (fun p => f (j,p)) = 0 by
    funext p
    exact congrFun (hh p.1) p.2
  intro j
  apply distinguish (n:=a) h Sum.inl Sum.inl_injective
  intro i b
  have z := congrFun hf (i,j,b)
  simp only [mulVecLin_apply,mulVec,dotProduct,rhsB,of_apply,
    Fintype.sum_prod_type,ite_mul,zero_mul,Pi.zero_apply] at z
  rw [sum_comm] at z
  simpa [s] using z

set_option maxHeartbeats 600000 in
theorem level_zero (G : B1 a d) (h : 2 ≤ a+d) :
    finrank (K a d) (spaceA G 0) = finrank (K a d) (spaceB G 0) := by
  have keyA : ker (zeroA a d 0).mulVecLin = ker (rhsB a d 0)ᵀ.mulVecLin := by
    apply Submodule.ext
    intro x
    simp only [mem_ker,mulVecLin_apply,mulVec,dotProduct,funext_iff,Pi.zero_apply,
      zeroA,rhsB,transpose_apply,of_apply]
    constructor <;> intro g r <;> simpa only [Prod.fst_swap,Prod.snd_swap,eq_comm] using! g r.swap
  have keyB : ker (zeroB a d 0).mulVecLin = ker (rhsA a d 0)ᵀ.mulVecLin := by
    apply Submodule.ext
    intro x
    simp only [mem_ker,mulVecLin_apply,mulVec,dotProduct,funext_iff,Pi.zero_apply,
      zeroB,rhsA,transpose_apply,of_apply]
    constructor <;> intro g r <;> simpa only [Prod.fst_swap,Prod.snd_swap,eq_comm] using! g r.swap
  have hs : (moments G 0)ᵀ = moments G 0 := by
    ext i j
    simp only [moments,transpose_apply,of_apply,Nat.add_comm]
  unfold spaceA spaceB
  rw [keyA,keyB]
  apply block_symmetry (moments G 0) (rhsB a d 0) (rhsA a d 0) hs _ (rhsB_inj h) (rhsA_inj h)
  simp [A]
  ring

end
end Harborth.EvenGrid
end
