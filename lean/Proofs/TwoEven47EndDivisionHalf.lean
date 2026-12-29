import TwoEven47EndDivisionPatch
/-! R95 (8.10). Complete a half of the symmetric column test. -/
namespace Harborth.TwoEven47.Inject.Division
open MvPolynomial Finset
open Harborth.Even47 (B1 K A s u weight velocity)
open Harborth.Even47.Ordered (weight_nonzero s_injective u_injective)
noncomputable section
variable {a b i j : ℕ} {G : B1 a b} {T : Tail a b} {J f g : Poly a b}
set_option maxHeartbeats 750000
variable {H : Ready G T J}

theorem py_bar (k : ℕ) (f : Poly a b) : py 0 (py k f) = py 0 f := by
  induction f using by_mono with
  | h x y s t =>
    simp only [py,onMono_apply]
    rw [show y+t-k+min (y+t) k=y+t by omega]
  | z => simp
  | add _ _ i j => simp only [map_add,i,j]
  | scale _ _ i => simp only [map_smul,i]

theorem lower_alt (f : Poly a b) : alt (lower (alt f)) = alt f := by
  have h : equal (rho f) = equal f := by
    induction f using by_mono with
    | h x y s t =>
      rw [rho_mono,equal,onMono_apply,onMono_apply]
      by_cases k : x=s
      · simp [k]
      · simp [k,Ne.symm k]
    | z => simp
    | add _ _ i j => simp only [map_add,i,j]
    | scale _ _ i => simp only [map_smul,i]
  have k : rho (alt f) = alt f := by rw [alt,map_add,rho_rho,add_comm]
  have z : equal (alt f) = 0 := by rw [alt,map_add,h,CharTwo.add_self_eq_zero]
  have q := split_polynomial (alt f)
  rw [k,z,add_zero] at q
  exact q.symm

def wing (H : Ready G T J) (j : ℕ) :=
  mono 0 1 1 0 * term H (j+1)

theorem wing_alt (hs : rho (term H i) = term H i) (hd : px 0 (term H i) = 0) :
    alt (wing H i) = X 1 * term H i := by
  have e := term_succ H i
  rw [hd,add_zero] at e
  have k : rho (term H (i+1)) = term H (i+1) := by
    apply mul_left_cancel₀ (show (xi : Poly a b) ≠ 0 from left_ne_zero_of_mul wz_ne)
    rw [← rho_xi,← map_mul,rho_xi,← e,hs]
  rw [alt,wing,map_mul,rho_mono,k,e]
  simp [mono,xi]; ring

theorem patch_alt (hs : rho (term H i) = term H i) (hd : px 0 (term H i) = 0) :
    alt (lower (patch H i)) = patch H i := by
  have k : patch H i = alt (py b (wing H i + totalY T i)) := by
    rw [patch,← wing_alt hs hd]
    simp only [alt,map_add,py_rho]
    ac_rfl
  rw [k,lower_alt]

theorem col_read (v : Valid H i)
    (hf : f ∈ span a b (outer a b)) :
    col G (term H i * f) = M G (shift T i * alt f) := by
  unfold alt
  induction hf using Submodule.span_induction with
  | mem f m =>
    obtain ⟨x,y,s,t,k,rfl⟩ := m
    rw [v.tests s k.2.1 x k.1 t k.2.2.2 y k.2.2.1,rho_mono,add_comm (mono _ _ _ _),mul_comm]
  | zero => simp
  | add f g _ _ h k =>
    rw [mul_add,map_add,h,k,map_add rho,add_add_add_comm f g,← map_add,← mul_add]
  | smul c f _ h => rw [mul_smul_comm,map_smul,h,map_smul,← smul_add,mul_smul_comm,map_smul]

theorem wing_eq (v : Valid H i) (hd : px 0 (term H (i+1)) = 0) :
    col G (mono 0 1 1 0 * (term H (i+1))^2) =
      col G (term H i * wing H (i+1)) := by
  have e := term_succ H (i+1)
  rw [hd,add_zero] at e
  rw [v.eq,wing,e]
  congr 1
  ring

theorem completion (h : ∀ r ≤ j, Valid H r) (hd : px 0 (term H (j+1)) = 0) :
    col G (mono 0 1 1 0 * (term H (j+1))^2) =
      col G (term H j * totalY T (j+1)) + M G (shift T j * patch H (j+1)) := by
  have v := h j le_rfl
  have k := patch_alt v.next_symm hd
  have m := lower_mem (patch_mem (H:=H) (i:=j+1) (fun r hr => h r (by omega)))
  let f := wing H (j+1) + (totalY T (j+1) + lower (patch H (j+1)))
  have bnd : py 0 f ∈ span a b (under a) := by
    have yh : totalY T (j+1) ∈ span a b (fun x _ s _ => x+s+1 < 2*a) := by
      rw [totalY,show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono]]
      exact shift_mem (shift_bound H.toRegular _) (by rintro x y s t ⟨d,k⟩;omega)
    have g : f ∈ span a b (fun x _ s _ => x+s+1 < 2*a) := by
      refine Submodule.add_mem _ (shift_mem (line H (j+1+1)).property ?_)
        (Submodule.add_mem _ yh (span_mono ?_ m))
      · unfold bounds; intros; omega
      · unfold outer; intros; omega
    apply span_map _ g
    intro x y s t p
    rw [py,onMono_apply]
    apply mono_mem; unfold under; omega
  have sym : rho (py 0 f) = py 0 f := by
    apply CharTwo.add_eq_zero.mp
    rw [← py_rho,← map_add,add_comm]
    have e : alt f = X 1 * term H (j+1) + (alt (totalY T (j+1)) + patch H (j+1)) := by
      rw [← wing_alt v.next_symm hd,← k]
      unfold f alt
      simp only [map_add]
      ac_rfl
    change py 0 (alt f) = 0
    rw [e,patch]
    simp only [alt,map_add,← py_rho,py_bar]
    rw [← add_assoc,CharTwo.add_self_eq_zero]
  have z := v.symmetric_vanish bnd sym
  rw [mul_comm,col_py,mul_comm] at z
  unfold f at z
  rw [mul_add,mul_add,map_add,map_add,col_read v m,k] at z
  rw [wing_eq v hd]
  exact CharTwo.add_eq_zero.mp z


#print axioms completion
end
end Harborth.TwoEven47.Inject.Division
