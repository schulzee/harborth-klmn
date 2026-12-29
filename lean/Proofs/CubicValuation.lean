import CubicValMid
/-! K567, §6, valuation separation of the common-row quartics.
The dual-space proof derives both degree equations from the row tests. -/
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Harborth.Family.Separation Polynomial
noncomputable section
set_option maxHeartbeats 1200000

theorem valuation (k K L : Type) [Field k] [Field K] [Field L] [CharP k 2] [CharP L 2]
    [Algebra (MvPolynomial (Fin 10) k) K] [IsFractionRing (MvPolynomial (Fin 10) k) K]
    [Algebra K[X] L] [IsFractionRing K[X] L]
    {s : Fin 11 → L} {u : Fin 8 → k} {v : Fin 8 → L}
    (hs : Function.Injective s)
    (h0 : s 0 = algebraMap K[X] L X)
    (hn : ∀ i, s i.succ = algebraMap K[X] L (C (other k K i)))
    (hu : Function.Injective u) (ind : SixColumn.Independent u)
    (hv : ∀ i, v i = algebraMap K[X] L
      (C (algebraMap (MvPolynomial (Fin 10) k) K (MvPolynomial.C (u i)))))
    (T : Fin 11 → Tournament (Fin 8)) (f : Fin 11 → Tri L 8) (c : L) (ρ : Fin 4 → L)
    (sym : ∀ i, Tri.Sym (f i))
    (cap : ∀ i b j, f i b j ≠ 0 → b.val+j.val ≤ 4)
    (lead : ∀ i, f i 4 0 = c * s i ^ 3)
    (low : ∀ i, ∀ p ≤ 3, ∀ q ≤ 3, test v (T i) (f i) p q = 0)
    (high : ∀ i, ∀ q : Fin 4, test v (T i) (f i) 4 q.val = (lagrangeWeight s i)⁻¹ * ρ q)
    (allmom : ∀ p q : ℕ, p+q ≤ 6 → (∑ i, lagrangeWeight s i ^ 2 * test3 v (T i) (f i) p q) = 0)
    (kmom : ∀ b j, (∑ i, lagrangeWeight s i * s i * f i b j) = 0) :
    c = 0 ∧ ∀ i, f i = 0 := by
  let ι : k →+* L := (algebraMap K[X] L).comp (C.comp (Val.emb k K))
  let _ := ι.toAlgebra
  have inc (x : k) : algebraMap k L x = algebraMap K[X] L (C (Val.emb k K x)) := rfl
  have eq : v = algebraMap k L ∘ u := funext hv
  subst v
  have valid (i) : Val.Valid u (T i) (f i) (lagrangeWeight s i) (Val.mainPart s c i) ρ := by
    refine ⟨sym i,cap i,low i,?_,by rw [lead,Val.mainPart]⟩
    intro q
    rw [high,← mul_assoc,mul_inv_cancel₀ (lagrangeWeight_ne_zero hs i),one_mul]
  have a := Val.high_eq hu ind valid allmom
  have m := Val.mid_eq hu ind valid kmom
  obtain ⟨zc,zρ⟩ := Val.scalar inc hs h0 hn a m
  exact ⟨zc,fun i => (valid i).zero hu ind (lagrangeWeight_ne_zero hs i) zρ
    (by simp [Val.mainPart,zc])⟩

#print axioms valuation
end
end Harborth.BasePaper.Spoke.Cubic

