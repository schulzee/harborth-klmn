import Detector
import Descent

/- Bridge from the determinant formulation of Conjecture D to the local tests
   in the ordinary-row argument. Node labels stay fixed when an order changes. -/
namespace Harborth.Paper2
open Harborth.Paper1

variable {K : Type} [Field K] {V : Type} [Fintype V] [DecidableEq V]
variable {n a b : ℕ}

noncomputable def rowTest (L : Tournament V) (w : V → K) (f g : BivPoly K a b) :=
  ∑ p : V, ∑ q : V, tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q *
    (w p - w q) * evalBiv f (w p) (w q) * evalBiv g (w q) (w p)

theorem rowTest_order (L : Tournament V) (w : V → K) (order : Fin n ≃ V)
    (h : ∀ i j, L.adj (order i) (order j) = if i < j then 1 else 0)
    (f g : BivPoly K a b) : rowTest L w f g = transitiveForm (w ∘ order) f g := by
  symm
  refine Fintype.sum_equiv order _ _ fun i => Fintype.sum_equiv order _ _ fun j => ?_
  rw [h, ← lagWt_eq_lagrangeWeight, ← lagWt_eq_lagrangeWeight, lagWt_reindex, lagWt_reindex]
  by_cases hi : i < j <;> simp [hi]

theorem rowTest_matrix (L : Tournament (Fin n)) (w : Fin n → K) (f g : BivPoly K a b) :
    rowTest L w f g =
      dotProduct (Function.uncurry f) ((biformMat L w a b).mulVec (Function.uncurry g)) := by
  rw [biformMat_quad]
  simp only [evalBivar,Fintype.sum_prod_type]
  rfl

theorem rowTest_iff (L : Tournament (Fin n)) (w : Fin n → K) :
    (biformMat L w a b).det ≠ 0 ↔
      ∀ f : BivPoly K a b, (∀ g, rowTest L w f g = 0) → f = 0 := by
  constructor
  · intro nd f tests
    have zero : Matrix.vecMul (Function.uncurry f) (biformMat L w a b) = 0 := by
      apply dotProduct_eq_zero
      intro g
      rw [← Matrix.dotProduct_mulVec]
      simpa only [rowTest_matrix,Function.uncurry_curry] using tests (Function.curry g)
    by_contra ne
    apply nd
    apply Matrix.exists_vecMul_eq_zero_iff.mp
    exact ⟨Function.uncurry f,fun h => ne (by funext i j; exact congrFun h (i,j)),zero⟩
  · intro test bad
    obtain ⟨f,ne,hf⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr bad
    have zero := test (Function.curry f) (by
      intro g
      rw [rowTest_matrix,Function.uncurry_curry,Matrix.dotProduct_mulVec,hf,zero_dotProduct])
    exact ne (by funext p; exact congrFun (congrFun zero p.1) p.2)

theorem transitive_any_order (size : a+b+3=n) (L : Tournament (Fin n))
    {w : Fin n → K} (hw : Function.Injective w) (order : Equiv.Perm (Fin n))
    (h : ∀ i j, L.adj (order i) (order j) = if i < j then 1 else 0) :
    (biformMat L w a b).det ≠ 0 := by
  apply (rowTest_iff L w).mpr
  intro f hf
  exact transitive_detector_nondegenerate size (hw.comp order.injective)
    (fun g => (rowTest_order L w order h f g).symm.trans (hf g))

/-- The row order may differ at every ordinary vertex. -/
theorem ordered_descent {m : ℕ} (nodes : Fin m → K) (hn : Function.Injective nodes)
    (w : V → K) (hw : Function.Injective w) (size : a+b+3=n)
    (L : Fin m → Tournament V) (order : Fin m → Fin n ≃ V)
    (ord : ∀ r i j, (L r).adj (order r i) (order r j) = if i < j then 1 else 0)
    (S : Set (Two.Table K a b))
    (degree : ∀ p ∈ S, ∀ i j, ((p i j).eval Polynomial.X).natDegree < m)
    (tests : ∀ p ∈ S, ∀ r g, rowTest (L r) w (Two.row p (nodes r)) g = 0)
    (divide : ∀ p ∈ S, ∀ q : Two.Table K a b,
      (∀ i j, p i j = (Polynomial.X - Polynomial.C Polynomial.X) * q i j) → q ∈ S)
    (p : Two.Table K a b) (hp : p ∈ S) : p = 0 :=
  Two.descent nodes hn (fun r => w ∘ order r) (fun r => hw.comp (order r).injective)
    size S degree (fun f hf r g =>
      (rowTest_order (L r) w (order r) (ord r) _ _).symm.trans (tests f hf r g)) divide p hp

#print axioms transitive_any_order
#print axioms ordered_descent

/-- The nondegeneracy conclusion persists under scalar extension. This allows all
the independent row and column labels to lie in one larger field. -/
theorem extend_detector {E : Type} [Field E] (φ : K →+* E)
    (L : Tournament (Fin n)) (w : Fin n → K)
    (det : (biformMat L w a b).det ≠ 0) : (biformMat L (φ ∘ w) a b).det ≠ 0 := by
  have hmap : φ.mapMatrix (biformMat L w a b) = biformMat L (φ ∘ w) a b := by
    ext i j
    change φ (biformMat L w a b i j) = _
    simp only [biformMat, Matrix.of_apply, lagrangeWeight, map_sum, map_mul, map_pow,
      map_sub, map_inv₀, map_prod, tourEntry_map, Function.comp_apply]
  rw [← hmap, ← RingHom.map_det]
  exact fun h => det (φ.injective (h.trans (map_zero φ).symm))

theorem small_row_zero (size : a+b+3=n) (small : min a b ≤ 2)
    (φ : GenField n (ZMod 2) →+* K) (L : Tournament (Fin n)) (f : BivPoly K a b)
    (tests : ∀ g, rowTest L (φ ∘ genNodes n (ZMod 2)) f g = 0) : f = 0 :=
  (rowTest_iff L _).mp (extend_detector φ L _ (conjd_small_side size small L).1) f tests

#print axioms small_row_zero
end Harborth.Paper2
