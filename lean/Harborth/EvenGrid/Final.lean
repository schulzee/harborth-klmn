import Harborth.EvenGrid.Inject
import Harborth.EvenGrid.Division
import Harborth.EvenGrid.End

/-!
# Injectivity for an even grid: Final
Paper: Section `sec:even`, Proposition `prop:inj`.
Parts: InjectSquare, InjectFinal, DivisionFinal. Last result: `first`.
-/

/-! ### InjectSquare -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K A s u)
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
end
end Harborth.EvenGrid.Inject
end

/-! ### InjectFinal -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
variable {G : B1 a b} {S : Tail a b} {J f : Poly a b} {i u w : ℕ}

theorem positive_of (_ha : 2 ≤ a) (hb : 2 ≤ b) (H : Core G S J) (h : DoneX G S J) :
    PositiveX G S :=
  positive hb H.toRegular h (square (fun hf hx => mask_rule G hf hx) H h.1)

theorem division (ha : 2 ≤ a) (hb : 2 ≤ b) (H : Core G S J)
    (dx : DoneX G S J) (dy : xi ∣ J ∧ PositiveY G S) :
    ∃ T' J', J = wz * J' ∧ Next G T' J' := by
  obtain ⟨g,e⟩ := double_dvd dy.1 dx.1
  refine ⟨divided S,g,e,divided_strong ha hb H dy.1 dx.1
    (positive_of ha hb H dx) dy.2,divided_deep ha hb H dy.1 dx.1 e,?_,?_⟩
  · apply mul_left_cancel₀ wz_ne
    rw [← rev_prod,← e,H.sym]
  · intro i p q r ne nq cross
    have h := H.vanJ i p q r ne nq cross
    rw [e,map_mul,tab_wz] at h
    change (s p + s r) * (u i + u q) * tab g i p q r = 0 at h
    apply (mul_eq_zero.mp h).resolve_left
    exact mul_ne_zero (fun t => ne (Harborth.Common.Ordered.s_injective (CharTwo.add_eq_zero.mp t)))
      (fun t => nq (Harborth.Common.Ordered.u_injective (CharTwo.add_eq_zero.mp t)))

end
end Harborth.EvenGrid.Inject
end

/-! ### DivisionFinal -/
section
namespace Harborth.EvenGrid.Inject.Division
open Harborth.Common (B1 K A)
open MvPolynomial Finset
noncomputable section
variable {a b j : ℕ} {G : B1 a b} {T : Tail a b} {J f g : Poly a b}

theorem px_py_diag (f : Poly a b) : px 0 (py 0 f) = diag f := by
  induction f using by_mono with
  | h x y s t =>
    simp only [py,px,onMono_apply]
    simp [mono,diag,rename_X,pow_add]; ring
  | z => simp [diag]
  | add _ _ i k => simp only [diag,map_add] at *; rw [i,k]
  | scale _ _ i => simp only [diag,map_smul] at *; rw [i]

theorem initial (H : Ready G T J) : Valid H 0 := by
  constructor
  · rw [term_zero,← py_rev,H.sym]
  · rw [term_zero,px_py_diag,H.alt]
  · intro e he g hg h hh i hi
    rw [term_zero,col_py,shift_zero]
    exact H.start e he g hg h hh i hi

theorem cancel {k : Type} [CommRing k] [CharP k 2] (a b c d : k) :
    a+b+c+(d+a+(b+c)) = d := by
  rw [show a+b+c+(d+a+(b+c)) = d + ((a+a)+(b+b)+(c+c)) by ac_rfl]
  simp [CharTwo.add_self_eq_zero]

theorem square_identity (H : Ready G T J) (h : ∀ r ≤ j, Valid H r) :
    col G (mono 0 1 1 0 * (term H (j+1))^2) = M G (xi * X 3 * shift T (j+1)^2) := by
  have m (i : ℕ) (f g : Poly a b) : test G T i (f+g) = test G T i f + test G T i g := by
    rw [test,mul_add,map_add]; rfl
  rw [expansion H j h (alternation H j (h j le_rfl)),mask H (by omega)]
  simp only [m,sum_add_distrib]
  rw [Division.direct H.toRegular,Division.reflected H.toRegular _ (by omega),cancel]

theorem all_valid (H : Ready G T J) : ∀ j, Valid H j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => exact initial H
    | succ j =>
      have v := ih j (by omega)
      refine ⟨v.next_symm,alternation H j v,?_⟩
      intro e he g hg h hh i hi
      exact derivative_eq (square_identity H (fun r hr => ih r (by omega))) e he.le g hg h hh i hi

theorem vanish (H : Ready G T J) : ∀ j, term H j = 0 := by
  suffices ∀ n j, 2*a ≤ j+n → term H j = 0 from fun j => this (2*a) j (by omega)
  intro n
  induction n with
  | zero =>
    intro j hj
    have m : term H j ∈ span a b (bounds a b j) := (EvenGrid.Inject.Division.line H j).property
    by_contra z
    obtain ⟨u,hu⟩ := support_nonempty.mpr z
    have := span_iff.mp m _ hu
    unfold bounds at this; omega
  | succ n ih =>
    intro j hj
    rw [(all_valid H j).eq,ih (j+1) (by omega),mul_zero]

end
end Harborth.EvenGrid.Inject.Division

namespace Harborth.EvenGrid.Inject
open Division Harborth.Common
variable {a b : ℕ} {G : B1 a b} {T : Tail a b} {J : Poly a b}

theorem first (_ha : 2 ≤ a) (_hb : 2 ≤ b) (H : Ready G T J) : DoneX G T J := by
  constructor
  · have h := py_dvd J
    rw [← term_zero H,vanish,add_zero] at h
    exact h
  · intro j hj e he g hg h hh i hi
    cases j with
    | zero => omega
    | succ j =>
      have l := derivative_eq (square_identity (j:=j) H (fun r _ => all_valid H r)) e he g hg h hh i hi
      rw [← l,vanish,zero_mul,map_zero]

end Harborth.EvenGrid.Inject
end
