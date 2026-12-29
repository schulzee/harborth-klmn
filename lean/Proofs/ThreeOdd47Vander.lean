import ThreeOdd47Grid
import Even47Rank
import Even47Grid

namespace Harborth.ThreeOdd47.Mixed
open Even47 (F specialize_rank)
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

#print axioms distinguish
end
end Harborth.ThreeOdd47.Mixed

