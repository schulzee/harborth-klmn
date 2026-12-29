import TwoEven47InjectAPI
namespace Harborth.TwoEven47.Inject.Division
open Harborth.Even47 (B1 K A)
open MvPolynomial Finset
noncomputable section
variable {a b j : ℕ} {G : B1 a b} {T : Tail a b} {J f g : Poly a b}

def coeffs (T : Tail a b) (j : ℕ) : Poly a b :=
  ∑ l ∈ Ico j (a+b+1), l.choose j • (mono (l-j) l 0 0 * T.e l)

def next (T : Tail a b) (j : ℕ) : Poly a b :=
  ∑ l ∈ Ico j (a+b+1), l.choose j • (mono (l-j) l 0 0 * T.r (l+1))

def theta : Poly a b := X 0 * X 1 + v


theorem nmem {P : Pred} {f : Poly a b} (n : ℕ) (h : f ∈ span a b P) :
    n • f ∈ span a b P := by
  induction n with
  | zero => rw [zero_nsmul]; exact Submodule.zero_mem _
  | succ n ih => rw [succ_nsmul]; exact Submodule.add_mem _ ih h


def rho : Poly a b →ₐ[K a b] Poly a b := rename ![2,1,0,3]

theorem rho_mono (x y s t : ℕ) :
    rho (mono x y s t : Poly a b) = mono s y x t := by
  simp [rho,mono,rename_X]; ac_rfl

theorem rho_rho (f : Poly a b) : rho (rho f) = f := by
  induction f using by_mono with
  | h => rw [rho_mono,rho_mono]
  | z => simp
  | add _ _ i j => simp only [map_add,i,j]
  | scale _ _ i => simp only [map_smul,i]

theorem rho_xi : rho (xi : Poly a b) = xi := by simp [rho,xi,rename_X,add_comm]

theorem py_rev (f : Poly a b) : py 0 (rev f) = rho (py 0 f) := by
  induction f using by_mono with
  | h => rw [rev_mono]; simp [py,onMono_apply,rho_mono,add_comm]
  | z => simp [rev]
  | add _ _ i j => simp only [rev,map_add] at *; rw [i,j]
  | scale _ _ i => simp only [rev,map_smul] at *; rw [i]

theorem px_rho (f : Poly a b) : px 0 (rho f) = px 0 f := by
  induction f using by_mono with
  | h => rw [rho_mono]; simp [px,onMono_apply,add_comm]
  | z => simp
  | add _ _ i j => simp only [map_add,i,j]
  | scale _ _ i => simp only [map_smul,i]

theorem py_dvd (f : Poly a b) : eta ∣ f + py 0 f := by
  induction f using by_mono with
  | h x y s t =>
    have h := dvd_mul_of_dvd_right (factor (X 1 : Poly a b) (X 3) y t 0) (X 0^x * X 2^s)
    rw [py,onMono_apply]
    unfold eta mono
    convert h using 1
    ring
  | z => simp
  | add _ _ i j => rw [map_add,add_add_add_comm]; exact dvd_add i j
  | scale _ _ i =>
    rw [map_smul,← smul_add,smul_eq_C_mul]
    exact dvd_mul_of_dvd_right i _

theorem col_py (G : B1 a b) (f g : Poly a b) :
    col G (py 0 f * g) = col G (f * g) := by
  obtain ⟨u,hu⟩ := py_dvd f
  apply CharTwo.add_eq_zero.mp

  rw [add_comm,← map_add,← add_mul,hu,mul_assoc,col_eta]

def bounds (a b j : ℕ) : Pred := fun x y s t =>
  x+s+j+1 < 2*a ∧ y+1 < 2*b ∧ t = 0

theorem split_center (T : Tail a b) (J : Poly a b) :
    J = center T J + (T.r 0 + rev (T.r 0)) := by
  rw [center,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem J_mem (H : Ready G T J) :
    J ∈ span a b (fun x y s t => x+s+1 < 2*a ∧ y+t+1 < 2*b ∧ x+t+1 < a+b ∧ y+s+1 < a+b) := by
  rw [split_center T J]
  have q := r_mem H.toRegular 0
  exact Submodule.add_mem _ (span_mono (by intros; omega) H.cen)
    (Submodule.add_mem _ (span_mono (by rintro _ _ _ _ ⟨d,h⟩; omega) q)
      (span_rev q (by rintro _ _ _ _ ⟨d,h⟩; omega)))

theorem initial_bound (H : Ready G T J) : py 0 J ∈ span a b (bounds a b 0) := by
  apply span_map (py 0) (J_mem H)
  intro x y s t h
  rw [py,onMono_apply]; apply mono_mem; unfold bounds; omega

theorem divide_bound (hf : f ∈ span a b (bounds a b j)) :
    ∃ g ∈ span a b (bounds a b (j+1)), f + px 0 f = xi*g := by
  induction hf using Submodule.span_induction with
  | mem f m =>
    obtain ⟨x,y,s,t,h,rfl⟩ := m
    rw [px,onMono_apply]
    simp only [Nat.sub_zero,Nat.min_zero]
    unfold bounds at h
    induction s generalizing x with
    | zero => exact ⟨0,Submodule.zero_mem _,by rw [Nat.add_zero,CharTwo.add_self_eq_zero,mul_zero]⟩
    | succ s ih =>
      obtain ⟨g,m,q⟩ := ih (x+1) (by omega)
      refine ⟨mono x y s t + g,Submodule.add_mem _ (mono_mem (by unfold bounds; omega)) m,?_⟩
      rw [mul_add,← q,show x+1+s=x+(s+1) by omega,
        show xi * (mono x y s t : Poly a b) = mono x y (s+1) t + mono (x+1) y s t by
          simp only [xi,mono,pow_succ]; ring]
      rw [add_assoc,← add_assoc (mono (x+1) y s t),CharTwo.add_self_eq_zero,zero_add]
  | zero => exact ⟨0,Submodule.zero_mem _,by simp⟩
  | add _ _ _ _ i k =>
    obtain ⟨u,m,h⟩ := i
    obtain ⟨v,n,l⟩ := k
    exact ⟨u+v,Submodule.add_mem _ m n,by rw [map_add,add_add_add_comm,h,l,mul_add]⟩
  | smul c _ _ i =>
    obtain ⟨u,m,h⟩ := i
    exact ⟨c • u,Submodule.smul_mem _ c m,by rw [map_smul,← smul_add,h,mul_smul_comm]⟩

def line (H : Ready G T J) :
    (j : ℕ) → ↥(span a b (bounds a b j))
  | 0 => ⟨py 0 J,initial_bound H⟩
  | j+1 => ⟨(divide_bound (line H j).property).choose,
    (divide_bound (line H j).property).choose_spec.1⟩

def term (H : Ready G T J) (j : ℕ) : Poly a b := (line H j).val

theorem term_zero (H : Ready G T J) : term H 0 = py 0 J := by rw [term,line]

theorem term_succ (H : Ready G T J) (j : ℕ) :
    term H j + px 0 (term H j) = xi * term H (j+1) := by
  unfold term
  rw [line]
  exact (divide_bound (line H j).property).choose_spec.2

def moment (H : Ready G T J) (j : ℕ) : Prop :=
  ∀ e < a, ∀ g < a, ∀ h ≤ b, ∀ i < b,
    col G (term H j * mono g i e h) =
    M G ((mono e i g h + mono g i e h) * shift T j)

structure Valid (H : Ready G T J) (j : ℕ) : Prop where
  symm : rho (term H j) = term H j
  diag : px 0 (term H j) = 0
  tests : moment H j

theorem Valid.eq {H : Ready G T J} {j : ℕ} (v : Valid H j) :
    term H j = xi * term H (j+1) := by simpa only [v.diag,add_zero] using term_succ H j

theorem Valid.next_symm {H : Ready G T J} {j : ℕ} (v : Valid H j) :
    rho (term H (j+1)) = term H (j+1) := by
  apply mul_left_cancel₀ (show (xi : Poly a b) ≠ 0 from left_ne_zero_of_mul wz_ne)
  rw [← rho_xi (a:=a) (b:=b)] -- both factors agree
  rw [← map_mul,rho_xi,← v.eq,v.symm]


def test (G : B1 a b) (T : Tail a b) (j : ℕ) (f : Poly a b) :=
  M G (xi * X 3 * shift T j * f)

def Alternation (H : Ready G T J) : Prop :=
  ∀ j, Valid H j → px 0 (term H (j+1)) = 0

def Expansion (H : Ready G T J) : Prop :=
  ∀ j, (∀ r ≤ j, Valid H r) → px 0 (term H (j+1)) = 0 →
  col G (mono 0 1 1 0 * (term H (j+1))^2) =
    col G (J * (xi * X 3 * shift T (2*(j+1)))) + test G T (2*(j+1)) (center T J) +
    ∑ r ∈ range (2*(j+1)), test G T (r+1)
      (coeffs T (2*(j+1)-(r+1)) + rev (coeffs T (2*(j+1)-(r+1))))

#print axioms divide_bound
#print axioms Valid.next_symm
end
end Harborth.TwoEven47.Inject.Division
