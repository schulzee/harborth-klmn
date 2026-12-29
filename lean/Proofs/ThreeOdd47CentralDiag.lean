import ThreeOdd47CentralStart
namespace Harborth.ThreeOdd47.Slot
open MvPolynomial Finset
open Harborth.Even47 (weight)
open Harborth.Even47.Ordered (weight_nonzero)
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b} {f c : Poly a b}

theorem diag_vander (hf : Next G f) (hr : rev f = f) (hz : ordered G f = 0) :
    diag f = 0 := by
  let w (p : O a) (q : O b) := (weight x p * weight y q)^2 * atPair (p,q) (p,q) f
  have e (u : O a) (v : O b) :
      ∑ p, ∑ q, w p q * y q ^ v.val * x p ^ u.val = 0 := by
    obtain ⟨i,j,h₁,h₂,h₃⟩ : ∃ i j : ℕ, i ≤ a ∧ j ≤ a ∧ u.val=i+j :=
      ⟨min a u.val,u.val-a,by omega,by omega,by omega⟩
    obtain ⟨k,l,h₄,h₅,h₆⟩ : ∃ k l : ℕ, k ≤ b ∧ l ≤ b ∧ v.val=k+l :=
      ⟨min b v.val,v.val-b,by omega,by omega,by omega⟩
    rw [← diag_moments hf hr hz i j l k h₁ h₂ h₅ h₄,fold_diag,h₃,h₆]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [at_mul,at_mono,pow_add,pow_add]
    unfold w
    ring
  have d (v : O b) : (fun p => ∑ q, w p q * y q ^ v.val) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero xin
    intro u
    simp only [sum_mul]
    exact e u v
  have g (p : O a) : w p = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero yin (fun v => congrFun (d v) p)
  refine diag_of_grid (span_mono (by intros; omega) (directed_next hf)) ?_
  rintro ⟨p,q⟩
  simpa [w,weight_nonzero xin,weight_nonzero yin] using congrFun (g p) q

theorem prepare_next (hf : Next G f) (hz : ordered G f = 0) :
    ∃ S, Prepared G S ∧ f = S.J := by
  have hr : rev f = f := by
    obtain ⟨S,_,c,_,s,rfl⟩ := hf
    rw [rev_add,rev_J,s]
  have hd := diag_vander hf hr hz
  have hq := directed_next hf
  obtain ⟨S,hs,c,hc,s,rfl⟩ := hf
  rw [diag_add,diag_J,zero_add] at hd
  obtain ⟨p,hp,ep⟩ := half_central hc s hd
  have eq : S.J + c = (correct S p).J := by
    rw [ep,correct_J,System.J,System.r,nilB hs,add_zero]
  rw [eq] at hz hq
  exact ⟨_,sym_prepared (Or.inr (correct_central hs hp)) rfl hz hq,eq⟩

#print axioms diag_vander
#print axioms prepare_next
end
end Harborth.ThreeOdd47.Slot
