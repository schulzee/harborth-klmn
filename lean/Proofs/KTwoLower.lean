import KTwoPair
namespace Harborth.Two
open Harborth.Paper1 Polynomial
noncomputable section
variable {K : Type} [Field K] {m n c : ℕ} {L : Labels K m n} {D : Crossings m n c}
variable {p q : T K n}

theorem vanish (hp : Slice L p) :
    (∀ e, sample L p (L.b,L.s) e = 0) ∧ (∀ e, sample L p e (L.a,L.t) = 0) ∧
    (∀ i j, sample L p (i,L.s) (L.a,j) = 0) ∧
    (∀ i j, sample L p (L.b,j) (i,L.t) = 0) :=
  ⟨fun _ => hp _ _ _ _ (.inl rfl) (.inl rfl), fun _ => hp _ _ _ _ (.inr rfl) (.inr rfl),
   fun _ _ => hp _ _ _ _ (.inr rfl) (.inl rfl), fun _ _ => hp _ _ _ _ (.inl rfl) (.inr rfl)⟩

theorem cleanK (hp : Slice L p) (hq : Slice L q) : Clean L (kernel L p q) := by
  obtain ⟨a,b,c',d⟩ := vanish hp
  obtain ⟨e,f,g,h⟩ := vanish hq
  constructor <;> intros <;> simp [kernel,a,b,c',d,e,f,g,h]

theorem cleanTest (hp : Slice L p) {l r : K[X]} (hl : l.eval (L.x L.a) = 0)
    (hr : r.eval (L.x L.b) = 0) (g : BivPoly K (n/2) ((n-1)/2)) :
    Clean L (testK L p l r g) := by
  obtain ⟨a,b,c',d⟩ := vanish hp
  constructor <;> intros <;> simp [testK,a,b,c',d,hl,hr]

variable (R : RibbonData L D) (hm : 0 < m) (hn : 0 < n)
include R hm hn

theorem tests (hp : p ∈ nullspace L D) (i : Fin m) (g : BivPoly K (n/2) ((n-1)/2)) :
    transitiveForm (L.w ∘ R.perm i) (row p (L.x (R.ord i))) g = 0 := by
  obtain ⟨l,r,hl,hr,la,rb,li,ri,others⟩ :=
    rowIsolation hm L.x L.hx L.a L.b (R.ord i) L.ab (R.left i) (R.right i)
  have z := R.contract _ (testK_balanced L hm hn hp.1 hl hr g) (cleanTest hp.2.1 la rb g)
  have a (j) : sample L p (D.e j) (D.f j) = 0 := congrFun (congrArg Prod.fst hp.2.2) j
  have b (j) : sample L p (D.f j) (D.e j) = 0 := congrFun (congrArg Prod.snd hp.2.2) j
  have off (j) (_ : j ∈ Finset.univ) (ne : j ≠ i) :
      star (testK L p l r g) (R.ord j) (R.perm j) = 0 := by
    rcases mul_eq_zero.mp (others _ (R.inj.ne ne)) with h|h <;> simp [star,testK,h]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) off] at z
  apply row_test_zero L _ _ p l r g li ri
  simpa only [testK,a,b,mul_zero,zero_mul,add_zero,Finset.sum_const_zero,zero_add,star] using z

theorem trivial_kernel [Infinite K] (hp : p ∈ nullspace L D) : p = 0 := by
  apply descent (L.x ∘ R.ord) (L.hx.comp R.inj) (fun i => L.w ∘ R.perm i)
    (fun i => L.hw.comp (R.perm i).injective) (by omega) (nullspace L D) _ _ _ p hp
  · intro f h i j
    have := (h.1 i j).diag
    omega
  · intro f h i g
    exact tests R hm hn h i g
  · intro f h q e
    exact stable h e

omit R hm hn in
def evaluation (L : Labels K m n) (D : Crossings m n c) : T K n →ₗ[K] Coordinates K c where
  toFun := coords L D
  map_add' := by
    intro x y
    ext <;> simp [coords, sample, value, atXY, evalBiv, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro a x
    ext <;> simp [coords, sample, value, atXY, evalBiv, Finset.mul_sum, mul_assoc, eval_smul]

def weights (L : Labels K m n) (D : Crossings m n c) (i : Fin c) :=
  wt L (D.e i) * wt L (D.f i) * (L.x (D.e i).1 - L.x (D.f i).1) *
    (L.w (D.e i).2 - L.w (D.f i).2)

theorem isotropic (bp : Bounded m p) (bq : Bounded m q) (hp : Slice L p) (hq : Slice L q) :
    cross (weights L D) (coords L D p) (coords L D q) = 0 := by
  have z := R.contract _ (kernel_balanced L hm hn bp bq) (cleanK hp hq)
  have noStar (i : Fin m) : star (kernel L p q) (R.ord i) (R.perm i) = 0 := by
    simp [star,kernel]
  simp only [noStar, Finset.sum_const_zero, add_zero] at z
  rw [← z]
  apply Finset.sum_congr rfl
  intro i _
  simp only [coords,weights,kernel]
  ring

theorem two_lower [Infinite K] : Harborth.MainConjecture.H 2 m n ≤ c := by
  obtain ⟨F,inj,props⟩ := spaceEmbed L
  apply crossingBound m n hm hn (weights L D) _ ((evaluation L D).comp F)
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p e
    exact inj ((trivial_kernel R hm hn (p := F p) ⟨(props p).1,(props p).2,e⟩).trans F.map_zero.symm)
  · intro p q
    exact isotropic R hm hn (props p).1 (props q).1 (props p).2 (props q).2
  · intro i
    have ne (e) : wt L e ≠ 0 :=
      mul_ne_zero (lagrangeWeight_ne_zero L.hx _) (lagrangeWeight_ne_zero L.hw _)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (ne _) (ne _))
      (sub_ne_zero.mpr (L.hx.ne (D.rows i)))) (sub_ne_zero.mpr (L.hw.ne (D.cols i)))

#print axioms two_lower
end
end Harborth.Two
