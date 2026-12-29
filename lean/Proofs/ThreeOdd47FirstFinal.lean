import ThreeOdd47FirstCorrection
import ThreeOdd47TransferCompletionSeries
import ThreeOdd47TransferTelescoping
import ThreeOdd47TransferFinal

/-! R96 Proposition 8.3. The inner rectangle is the zero-corner case of
(8.11). Pairing the remaining corners gives (8.16), then the induction
gives the first division. The two-axis transfer follows from §§9–10. -/
namespace Harborth.ThreeOdd47.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b r j m n u v' : ℕ} {G : B1 a b 1} {S : System a b}
variable {f g : Poly a b}

theorem move (ha : 2 ≤ a) (hb : 2 ≤ b) (H : Lift G S ∨ Central G S) : Move H := by
  intro r f p
  have k : f ∈ span a b (permitted G S) := by
    apply span_mono _ p
    intro x y s t e
    unfold permitted
    exact ⟨by omega,by omega,by omega,by omega,fun _ => ⟨e.1,e.2.1⟩,
      fun l => ⟨e.1,e.2.1,e.2.2.2.2 l⟩⟩
  have d : f ∈ span a b (rectB (a-1) b (a-1) b) :=
    span_mono (by unfold rectB; intros; omega) p
  have z : xi * (rho f + rev f) ∈ span a b (full a b) := by
    have m : rho f ∈ span a b (rectB (a-1) b (a-1) b) := by
      apply span_map rho.toLinearMap d
      intro x y s t e
      rw [AlgHom.toLinearMap_apply,rho_mono]
      exact mono_mem (by unfold rectB at *; omega)
    exact span_mul xi_mem (Submodule.add_mem _ m (span_rev d (by unfold rectB; intros; omega)))
      (by unfold rectB full; intros; omega)
  have w : eta ∣ rho f + rev f := by
    simpa only [map_add,py_rho_base,py_rev,CharTwo.add_self_eq_zero,add_zero] using py_dvd (rho f + rev f)
  have e := total_free H (r+1) z (mul_dvd_mul (dvd_refl (xi : Poly a b)) w)
  rw [← sym,diff_total H ha hb _ k,diff_B_inner H _ d ha,add_zero,test,test,sym]
  apply CharTwo.add_eq_zero.mp
  rw [← map_add,← mul_add,add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,add_comm (rev f)]
  rw [mul_comm xi,mul_assoc]
  exact e

theorem cancel {k : Type} [CommRing k] [CharP k 2] (a b c d e : k) :
    a + b + c + (d+a+(b+c+e)+(e+0)) = d := by
  rw [show a + b + c + (d+a+(b+c+e)+(e+0)) =
    d + ((a+a)+(b+b)+(c+c)+(e+e)+0) by ac_rfl]
  simp [CharTwo.add_self_eq_zero]

theorem squares (ha : 2 ≤ a) (hb : 2 ≤ b) (P : Prepared G S) : Squares P.kind := by
  intro j h hd
  have c (i : ℕ) :
      ∑ r ∈ range (2*i), M G (X 1 * coeffs S.B r * coeffs S.B (2*i-(r+1))) = 0 := by
    apply mirror
    intro p q e
    rw [show 2*i-(p+1)=q by omega,show 2*i-(q+1)=p by omega]
    congr 1
    ac_rfl
  rw [First.Square,expansion P (move ha hb P.kind) j h hd,First.mask P (by omega)]
  have corr := correction P.kind ha hb
  unfold sym at corr
  simp only [corr,sum_add_distrib]
  rw [First.direct P.kind (by omega),First.reflected P.kind,c,cancel]

theorem first : Goal := by
  intro a b ha hb G S P
  exact conclude P (alternation P.kind) (squares ha hb P)

theorem transfer : TransferGoal := Transfer.of_first first

#print axioms move
#print axioms squares
#print axioms first
#print axioms transfer
end
end Harborth.ThreeOdd47.Slot.First
