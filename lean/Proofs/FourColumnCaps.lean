import FourColumnCapsResidue

/-! Section 6, step 1. On four columns a cubic is determined by its
samples. The vanishing top row and its transpose therefore disappear in
every horizontal coefficient box, including off the sampled columns. -/
namespace Harborth.BasePaper.Spoke.Four
open NoPole Harborth.ParallelSmallOdd Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] {a : ℕ}

private lemma scalar_inj [Infinite K] {n : ℕ} {f : Fin n → K}
    (h : ∀ y, ∑ i, f i * y ^ i.val = 0) : ∀ i, f i = 0 := by
  let w : Fin n → K := fun i => Infinite.natEmbedding K i.val
  have hw : Function.Injective w := (Infinite.natEmbedding K).injective.comp Fin.val_injective
  exact fun i => congrFun (uni_inj hw (fun j => h (w j))) i

private lemma transpose [Infinite K] {A B : Box K a}
    (h : ∀ s t, ev _ s t A = ev _ t s B) : ∀ r q, A r q = B q r := by
  have z (s t : K) : ∑ r, (∑ q, (A r q - B q r) * t ^ q.val) * s ^ r.val = 0 := by
    have u := sub_eq_zero.mpr (h s t)
    simp only [ev_apply,evalBiv] at u
    rw [sum_comm (f:=fun i j => B i j * t^i.val * s^j.val)] at u
    simp only [sum_mul,sub_mul,sum_sub_distrib]
    simpa only [mul_right_comm (A _ _) _ _] using u
  intro r q
  apply sub_eq_zero.mp
  exact scalar_inj (f:=fun k => A r k - B k r)
    (fun t => scalar_inj (f:=fun i => ∑ j, (A i j - B j i)*t^j.val) (fun s => z s t) r) q

private lemma cubic {u : Fin 4 → K} (hu : Function.Injective u)
    (V : NoPole.Tensor K a 3) (r q : Fin (a+1))
    (z : ∀ i j, NoPole.sample V (u i) (u j) r q = 0) :
    ∀ i j, V i j r q = 0 := by
  let A := fun i j => V i j r q
  have e (i j) : core A (u i) (u j) = 0 := by
    simpa only [sample_eq,core,series,Finset.sum_apply,Pi.smul_apply,A] using z i j
  intro i
  exact series_inj hu le_rfl (c:=A i) (fun j =>
    series_inj hu le_rfl (c:=fun r => series (A r) (u j)) (fun k => e k j) i)

theorem caps [Infinite K] (u : Fin 4 → K) (hu : Function.Injective u)
    (V : NoPole.Tensor K (a+1) 3)
    (sym : ∀ x y z w : K, ev _ y w (NoPole.sample V x z) = ev _ w y (NoPole.sample V z x))
    (zero : ∀ i j (y : K), ∑ k, NoPole.sample V (u i) (u j) (Fin.last (a+1)) k * y^k.val = 0) :
    ∃ W : NoPole.Tensor K a 3, (∀ i j s t, ev _ s t (W i j) = ev _ s t (V i j)) ∧
      (∀ i j, W i j = 0 ↔ V i j = 0) := by
  have row (k i j) : V i j (Fin.last (a+1)) k = 0 :=
    cubic hu V _ k (fun m n => scalar_inj (zero m n) k) i j
  have colZero (k i j) : V i j k (Fin.last (a+1)) = 0 := by
    apply cubic hu V
    intro m n
    rw [transpose (fun s t => sym (u m) s (u n) t)]
    exact scalar_inj (zero n m) k
  let W : NoPole.Tensor K a 3 := fun i j r q => V i j r.castSucc q.castSucc
  refine ⟨W,?_,?_⟩
  · intro i j s t
    simp only [ev_apply,evalBiv,W]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [row,zero_mul,sum_const_zero,add_zero]
    refine sum_congr rfl fun r _ => ?_
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [colZero,zero_mul,add_zero,Fin.val_castSucc]
  · intro i j
    constructor
    · intro h
      funext r q
      cases r using Fin.lastCases with
      | last => exact row q i j
      | cast r =>
        cases q using Fin.lastCases with
        | last => exact colZero _ i j
        | cast q => exact congrFun (congrFun h r) q
    · intro h
      funext r q
      exact congrFun (congrFun h r.castSucc) q.castSucc

#print axioms caps
end
end Harborth.BasePaper.Spoke.Four
