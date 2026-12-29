import TripOneEmbed
namespace Harborth.TripArc.One
open Harborth.Two Harborth.MainConjecture Harborth.Paper1 Polynomial Module
noncomputable section
variable {K : Type} [Field K] {m n c : ℕ} {L : Labels K m n} {D : Crossings m n c}
  {p q : T K n}

structure Clean (A : Matrix2 K m n) : Prop where
  col : ∀ i j k, A (i,j) (k,j) = 0
  left : ∀ e, A (0,0) e = 0
  right : ∀ e, A e (0,0) = 0
  special : ∀ j k, A (0,j) (0,k) = 0

structure Data (L : Labels K m n) (D : Crossings m n c) where
  perm : Row m → Equiv.Perm (Row n)
  contract : ∀ A, Balanced L A → Clean A →
    (∑ i, (A (D.e i) (D.f i) + A (D.f i) (D.e i))) +
      (∑ i, star A i (perm i)) = 0

theorem divide [Infinite K] (hp : Slice L p)
    (h : ∀ i j, p i j = (X - C X) * q i j) : Slice L q := by
  intro y v
  obtain ⟨f,hf⟩ := value_right q (L.x 0) (L.w 0) v
  have z : (X - C (L.x 0)) * f = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_mul, eval_sub, eval_X, eval_C, hf, ← value_factor h, hp t v, eval_zero]
  rw [(mul_eq_zero.mp z).resolve_left (X_sub_C_ne_zero _)] at hf
  simpa using (hf y).symm

theorem vanish (hp : Slice L p) (e : Cell m n) : sample L p (0,0) e = 0 := hp _ _

variable (R : Data L D) (hm : 0 < m) (hn : 0 < n)
include R hm hn

private theorem trivial [Infinite K] (hp : Bounded m p) (hs : Slice L p) (hzero : coords L D p = 0) :
    p = 0 := by
  let ord : Fin m → Row m := fun i => i.succ.succ
  let S : Set (T K n) := {f | Bounded m f ∧ Slice L f ∧ coords L D f = 0}
  apply descent (L.x ∘ ord) (L.hx.comp (fun _ _ h => Fin.succ_injective _ (Fin.succ_injective _ h)))
    (fun i => L.w ∘ R.perm (ord i)) (fun i => L.hw.comp (R.perm (ord i)).injective)
    (by omega) S _ _ _ p ⟨hp,hs,hzero⟩
  · intro f h i j
    have := (h.1 i j).diag
    omega
  · intro f h i g
    let a : Row m := 1
    let b : Row m := 0
    obtain ⟨l,r,hl,hr,_,rb,li,ri,others⟩ :=
      rowIsolation hm L.x L.hx a b (ord i) Fin.zero_ne_one.symm
        (by intro e; have h : 1 = i.val+1+1 := congrArg Fin.val e; omega)
        (Fin.succ_ne_zero _).symm
    have z := R.contract _ (testK_balanced L hm hn h.1 hl hr g)
      (by
        change r.eval (L.x 0) = 0 at rb
        constructor <;> intros <;> simp [testK,rb,vanish h.2.1])
    have ef (j) : sample L f (D.e j) (D.f j) = 0 := congrFun (congrArg Prod.fst h.2.2) j
    have fe (j) : sample L f (D.f j) (D.e j) = 0 := congrFun (congrArg Prod.snd h.2.2) j
    have off (j) (_ : j ∈ Finset.univ) (ne : j ≠ ord i) :
        star (testK L f l r g) j (R.perm j) = 0 := by
      rcases mul_eq_zero.mp (others j ne) with h|h <;> simp [Two.star,testK,h]
    rw [Finset.sum_eq_single_of_mem (ord i) (Finset.mem_univ _) off] at z
    apply row_test_zero L (ord i) _ f l r g li ri
    simpa only [testK,ef,fe,mul_zero,zero_mul,add_zero,Finset.sum_const_zero,zero_add,Two.star] using z
  · intro f h q e
    refine ⟨fun i j => ?_, divide h.2.1 e, coord_divide e h.2.2⟩
    apply Box.divide
    rw [← e]
    exact h.1 i j

private theorem iso (bp : Bounded m p) (bq : Bounded m q) (sp : Slice L p) (sq : Slice L q) :
    cross (weights L D) (coords L D p) (coords L D q) = 0 := by
  have z := R.contract _ (kernel_balanced L hm hn bp bq) (by constructor <;> intros <;> simp [kernel, vanish sp, vanish sq])
  have noStar (i : Row m) : star (kernel L p q) i (R.perm i) = 0 := by
    simp [Two.star,kernel]
  simp only [noStar, Finset.sum_const_zero, add_zero] at z
  rw [← z]
  apply Finset.sum_congr rfl
  intro i _
  simp only [coords,weights,kernel]
  ring

theorem lower [Infinite K] : H 1 (m+1) (n+1) ≤ c := by
  obtain ⟨F,inj,props⟩ := spaceEmbed L
  let ev := (evaluation L D).comp F
  have injEv : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f e
    exact inj ((trivial R hm hn (props f).1 (props f).2 e).trans F.map_zero.symm)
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
    exact iso R hm hn (props x).1 (props y).1 (props x).2 (props y).2
  have bound := Submodule.finrank_mono sub
  have nd : B.Nondegenerate := perfect (weights L D) hw
  rw [LinearMap.BilinForm.finrank_orthogonal nd, LinearMap.finrank_range_of_inj injEv,
    finrank_prod, finrank_pi, Fintype.card_fin, dimension K hm hn] at bound
  omega


#print axioms lower
end
end Harborth.TripArc.One
