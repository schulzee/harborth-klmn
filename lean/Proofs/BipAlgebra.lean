import KTwoLower

/-! K2mn Corollary 4.1. The bipartite grid has no phantom cells, so the
full coefficient box survives and there is no slice condition. -/
namespace Harborth.Bip
open Harborth.Two Harborth.MainConjecture Harborth.Paper1 Polynomial Module
noncomputable section
variable {K : Type} [Field K] {m n c : ℕ} {L : Labels K m n} {D : Crossings m n c}
  {p q : T K n}

structure Data (L : Labels K m n) (D : Crossings m n c) where
  perm : Row m → Equiv.Perm (Row n)
  contract : ∀ A, Balanced L A → (∀ i j k, A (i,j) (k,j) = 0) →
    (∑ i, (A (D.e i) (D.f i) + A (D.f i) (D.e i))) +
      (∑ i, star A i (perm i)) = 0

private def pack {R : Type} [Semiring R] {d : ℕ} (f : Fin (d+1) → R) : R[X] :=
  ∑ j : Fin (d+1), monomial (j : ℕ) (f j)

private lemma coeff_pack {R : Type} [Semiring R] {d : ℕ} (f : Fin (d+1) → R) (k : ℕ) :
    (pack f).coeff k = if h : k < d+1 then f ⟨k,h⟩ else 0 := by
  rw [pack, finsetSum_coeff]
  split
  · rename_i h
    rw [Finset.sum_eq_single_of_mem ⟨k,h⟩ (Finset.mem_univ _)]
    · simp
    · intro j _ ne
      exact coeff_monomial.trans (if_neg (fun e => ne (Fin.ext e)))
  · rename_i h
    exact Finset.sum_eq_zero fun j _ => coeff_monomial.trans (if_neg (by omega))

private lemma degree_pack {R : Type} [Semiring R] {d : ℕ} (f : Fin (d+1) → R) :
    (pack f).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le Finset.univ (fun i : Fin (d+1) => monomial i (f i)) fun i _ => (natDegree_monomial_le _).trans
    (Nat.le_of_lt_succ i.isLt)

private def embed (K : Type) [Field K] (m n : ℕ) : (Grid m × Grid n → K) →ₗ[K] T K n where
  toFun f i j := pack fun y : Fin ((m-1)/2+1) =>
    pack fun x : Fin (m/2+1) => f ((x,y),(i,j))
  map_add' f g := by
    funext i j
    apply Polynomial.ext
    intro y
    simp only [Pi.add_apply, coeff_add, coeff_pack]
    split
    · apply Polynomial.ext
      intro x
      simp only [coeff_add, coeff_pack]
      split <;> simp
    · simp
  map_smul' a f := by
    funext i j
    apply Polynomial.ext
    intro y
    simp only [Pi.smul_apply, coeff_smul, coeff_pack, RingHom.id_apply]
    split
    · apply Polynomial.ext
      intro x
      simp only [coeff_smul, coeff_pack]
      split <;> simp
    · simp

private theorem embed_inj : Function.Injective (embed K m n) := by
  intro f g h
  funext z
  obtain ⟨⟨x,y⟩,i,j⟩ := z
  have eq := congrArg (fun r : T K n => ((r i j).coeff y).coeff x) h
  simpa [embed, coeff_pack, x.isLt, y.isLt] using eq

private theorem embed_bounded (f : Grid m × Grid n → K) : Bounded m (embed K m n f) := by
  intro i j
  refine ⟨degree_pack _, ?_⟩
  intro y
  simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, coeff_pack]
  split
  · exact degree_pack _
  · simp


variable (R : Data L D) (hm : 0 < m) (hn : 0 < n)
include R hm hn

private theorem trivial (hp : Bounded m p) (hzero : coords L D p = 0) :
    p = 0 := by
  let ord : Fin m → Row m := Fin.castLE (by omega)
  let S : Set (T K n) := {f | Bounded m f ∧ coords L D f = 0}
  apply descent (L.x ∘ ord) (L.hx.comp (Fin.castLE_injective _))
    (fun i => L.w ∘ R.perm (ord i)) (fun i => L.hw.comp (R.perm (ord i)).injective)
    (by omega) S _ _ _ p ⟨hp,hzero⟩
  · intro f h i j
    have := (h.1 i j).diag
    omega
  · intro f h i g
    let a : Row m := ⟨m,by omega⟩
    let b : Row m := ⟨m+1,by omega⟩
    obtain ⟨l,r,hl,hr,_,_,li,ri,others⟩ :=
      rowIsolation hm L.x L.hx a b (ord i) (by simp [a,b])
        (by intro e; have h : m = i.val := congrArg Fin.val e; omega)
        (by intro e; have h : m+1 = i.val := congrArg Fin.val e; omega)
    have z := R.contract _ (testK_balanced L hm hn h.1 hl hr g)
      (fun _ _ _ => by simp [testK])
    have ef (j) : sample L f (D.e j) (D.f j) = 0 := congrFun (congrArg Prod.fst h.2) j
    have fe (j) : sample L f (D.f j) (D.e j) = 0 := congrFun (congrArg Prod.snd h.2) j
    have off (j) (_ : j ∈ Finset.univ) (ne : j ≠ ord i) :
        star (testK L f l r g) j (R.perm j) = 0 := by
      rcases mul_eq_zero.mp (others j ne) with h|h <;> simp [Two.star,testK,h]
    rw [Finset.sum_eq_single_of_mem (ord i) (Finset.mem_univ _) off] at z
    apply row_test_zero L (ord i) _ f l r g li ri
    simpa only [testK,ef,fe,mul_zero,zero_mul,add_zero,Finset.sum_const_zero,zero_add,Two.star] using z
  · intro f h q e
    refine ⟨fun i j => ?_, coord_divide e h.2⟩
    apply Box.divide
    rw [← e]
    exact h.1 i j

private theorem iso (bp : Bounded m p) (bq : Bounded m q) :
    cross (weights L D) (coords L D p) (coords L D q) = 0 := by
  have z := R.contract _ (kernel_balanced L hm hn bp bq) (fun _ _ _ => by simp [kernel])
  have noStar (i : Row m) : star (kernel L p q) i (R.perm i) = 0 := by
    simp [Two.star,kernel]
  simp only [noStar, Finset.sum_const_zero, add_zero] at z
  rw [← z]
  apply Finset.sum_congr rfl
  intro i _
  simp only [coords,weights,kernel]
  ring

/-- Only the distinct labels in Data are needed. No infinitude assumption
is required for the full box because there is no slice to preserve. -/
theorem lowerAny : Z (m+2) (n+2) ≤ c := by
  let ev := (evaluation L D).comp (embed K m n)
  have inj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f e
    apply embed_inj
    rw [map_zero]
    exact trivial R hm hn (embed_bounded f) e
  have hw (i : Fin c) : weights L D i ≠ 0 := by
    have ne (e) : wt L e ≠ 0 :=
      mul_ne_zero (lagrangeWeight_ne_zero L.hx _) (lagrangeWeight_ne_zero L.hw _)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (ne _) (ne _))
      (sub_ne_zero.mpr (L.hx.ne (D.rows i)))) (sub_ne_zero.mpr (L.hw.ne (D.cols i)))
  let B := pairing (weights L D)
  have sub : ev.range ≤ B.orthogonal ev.range := by
    rintro _ ⟨y,rfl⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    rintro _ ⟨x,rfl⟩
    exact iso R hm hn (embed_bounded x) (embed_bounded y)
  have bound := Submodule.finrank_mono sub
  have nd : B.Nondegenerate := perfect (weights L D) hw
  rw [LinearMap.BilinForm.finrank_orthogonal nd, LinearMap.finrank_range_of_inj inj,
    finrank_prod, finrank_pi, finrank_pi, Fintype.card_fin, Fintype.card_prod,
    grid_card m hm, grid_card n hn] at bound
  unfold Z
  omega

theorem lower [Infinite K] : Z (m+2) (n+2) ≤ c := lowerAny R hm hn

#check lower
#print axioms lowerAny
#print axioms lower
end
end Harborth.Bip
