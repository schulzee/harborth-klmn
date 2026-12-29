import TwoEven47InjectReflected
import TwoEven47Derivative
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
variable {G : B1 a b} {S : Tail a b} {J f : Poly a b} {i u w : ℕ}

def Mask (G : B1 a b) : Prop :=
  ∀ {f : Poly a b}, f ∈ four a b (4*a-2) (4*b-2) (2*a+2*b-2) (2*a+2*b-2) →
    xi ∣ f → R G f = M G f + M G (rev f)

theorem four_J (H : Core G S J) :
    J ∈ four a b (2*a-1) (2*b-1) (a+b-1) (a+b-1) := by
  have m := Submodule.add_mem (four a b (2*a-1) (2*b-1) (a+b-1) (a+b-1))
    (span_mono (by rintro _ _ _ _ ⟨d,h⟩; omega) (other H))
    (span_mono (by rintro _ _ _ _ ⟨d,h⟩; omega) (r_mem H.toRegular 0))
  rwa [add_assoc,CharTwo.add_self_eq_zero,add_zero] at m

set_option maxHeartbeats 800000 in
theorem mask_size (H : Core G S J) (hu : u < i) (hw : w < i) :
    xi * (L u w * S.r (2*i)) * J ∈
      four a b (4*a-2) (4*b-2) (2*a+2*b-2) (2*a+2*b-2) := by
  have k : L u w * S.r (2*i) ∈ four a b (2*a-3) (2*b-2) (a+b-2) (a+b-3) :=
    shift_mem (r_mem H.toRegular _) (by rintro _ _ _ _ ⟨d,h⟩; omega)
  have m : xi * (L u w * S.r (2*i)) ∈ four a b (2*a-2) (2*b-2) (a+b-1) (a+b-2) :=
    span_mul xi_mem k (by intros; omega)
  exact span_mul m (four_J H) (by intros; omega)

theorem square (mask : Mask G) (H : Core G S J) (h : eta ∣ J) : Square G S := by
  intro i u w hi hu hw hw' kill g hg y hy t ht
  refine derivative ?_ a le_rfl g hg t ht y hy
  have e := mask (mask_size H hu hw') (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  rw [R_col G H.vanJ,col_eta_dvd G (dvd_mul_of_dvd_right h _),eq_comm,
    CharTwo.add_eq_zero] at e
  have d := second H hu hw' kill
  rw [mul_add,map_add,CharTwo.add_eq_zero] at d
  have l := last_free H hu hw'
  rw [mul_add,add_mul,map_add,third H hu hw' kill,add_zero] at l
  rw [show xi * X 3 * (mono u w 0 0 * S.r i)^2 =
      xi * L u w * (S.r i ^ 2) by simp [L,mono,two_mul,pow_add]; ring,
    direct H.toRegular hu hw' kill,← d]
  have r : rev (xi : Poly a b) = xi := by simp [xi,rev,flip,add_comm]
  have p (x y : Poly a b) : rev (x*y) = rev x * rev y := map_mul (rename flip) _ _
  rw [mul_assoc xi (L u w),e,p,p,p,r,H.sym]
  convert l using 2
  ring
#print axioms square
end
end Harborth.TwoEven47.Inject
