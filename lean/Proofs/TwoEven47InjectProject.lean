import TwoEven47InjectEval
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
variable {f g : Poly a b} {P Q : Pred}
def px (n : ℕ) : Poly a b →ₗ[K a b] Poly a b :=
  onMono fun x y s t => mono (x+s-n) y (min (x+s) n) t
def py (n : ℕ) : Poly a b →ₗ[K a b] Poly a b :=
  onMono fun x y s t => mono x (y+t-n) s (min (y+t) n)

theorem by_mono (C : Poly a b → Prop) (h : ∀ x y s t, C (mono x y s t))
    (z : C 0) (add : ∀ f g, C f → C g → C (f+g))
    (scale : ∀ (c : K a b) f, C f → C (c • f)) (f) : C f := by
  have hf := span_all f
  induction hf using Submodule.span_induction with
  | mem f m => obtain ⟨x,y,s,t,_,rfl⟩ := m; exact h x y s t
  | zero => exact z
  | add _ _ _ _ i j => exact add _ _ i j
  | smul c _ _ i => exact scale _ _ i

theorem px_base (n : ℕ) (f : Poly a b) : px n (px 0 f) = px n f := by
  induction f using by_mono with
  | h => simp [px,onMono_apply]
  | z => simp
  | add _ _ i j => simp only [map_add,i,j]
  | scale _ _ i => simp only [map_smul,i]

theorem py_base (n : ℕ) (f : Poly a b) : py n (py 0 f) = py n f := by
  induction f using by_mono with
  | h => simp [py,onMono_apply]
  | z => simp
  | add _ _ i j => simp only [map_add,i,j]
  | scale _ _ i => simp only [map_smul,i]

theorem px_xi (n : ℕ) (f : Poly a b) : px n (xi*f) = 0 := by
  induction f using by_mono with
  | h x y s t =>
    rw [show (xi : Poly a b) = mono 1 0 0 0 + mono 0 0 1 0 by simp [xi,mono],add_mul]
    simp [px,mono_mul,onMono_apply,add_left_comm,add_comm,CharTwo.add_self_eq_zero]
  | z => simp
  | add _ _ i j => rw [mul_add,map_add,i,j,zero_add]
  | scale _ _ i => rw [mul_smul_comm,map_smul,i,smul_zero]

theorem py_eta (n : ℕ) (f : Poly a b) : py n (eta*f) = 0 := by
  induction f using by_mono with
  | h x y s t =>
    rw [show (eta : Poly a b) = mono 0 1 0 0 + mono 0 0 0 1 by simp [eta,mono],add_mul]
    simp [py,mono_mul,onMono_apply,add_left_comm,add_comm,CharTwo.add_self_eq_zero]
  | z => simp
  | add _ _ i j => rw [mul_add,map_add,i,j,zero_add]
  | scale _ _ i => rw [mul_smul_comm,map_smul,i,smul_zero]

theorem px_v (f : Poly a b) : px 0 (v*f) = X 0 * X 3 * px 0 f := by
  induction f using by_mono with
  | h x y s t =>
    rw [show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
    simp only [mono_mul,px,onMono_apply]
    simp [mono,pow_add]; ring
  | z => simp
  | add _ _ i j => rw [mul_add,map_add,i,j,map_add,mul_add]
  | scale _ _ i => rw [mul_smul_comm,map_smul,i,map_smul,mul_smul_comm]

theorem py_v (f : Poly a b) : py 0 (v*f) = X 2 * X 1 * py 0 f := by
  induction f using by_mono with
  | h x y s t =>
    rw [show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
    simp only [mono_mul,py,onMono_apply]
    simp [mono,pow_add]; ring
  | z => simp
  | add _ _ i j => rw [mul_add,map_add,i,j,map_add,mul_add]
  | scale _ _ i => rw [mul_smul_comm,map_smul,i,map_smul,mul_smul_comm]

theorem factor (u v : Poly a b) (x s n : ℕ) :
    u+v ∣ u^x*v^s + u^(x+s-n)*v^min (x+s) n := by
  have h (p q : ℕ) : u+v ∣ u^p*v^q + u^(p+q) := by
    rw [pow_add,← mul_add,← CharTwo.sub_eq_add]
    apply dvd_mul_of_dvd_right
    rw [add_comm,← CharTwo.sub_eq_add]
    exact sub_dvd_pow_sub_pow _ _ _
  have k := dvd_add (h x s) (h (x+s-n) (min (x+s) n))
  rw [show x+s-n + min (x+s) n = x+s by omega,add_add_add_comm,
    CharTwo.add_self_eq_zero,add_zero] at k
  exact k

def low (f : Poly a b) := px (a-1) f + py (b-1) f + px (a-1) (py (b-1) f)

theorem divisible (f : Poly a b) : wz ∣ f + low f := by
  induction f using by_mono with
  | h x y s t =>
    have h := mul_dvd_mul (factor (X 0 : Poly a b) (X 2) x s (a-1))
      (factor (X 1) (X 3) y t (b-1))
    simp only [low,px,py,onMono_apply]; unfold mono wz
    convert h using 1
    ring
  | z => simp [low]
  | add f g i j =>
    rw [show low (f+g) = low f + low g by unfold low; simp only [map_add]; ac_rfl,
      add_add_add_comm]
    exact dvd_add i j
  | scale c f i =>
    rw [show low (c • f) = c • low f by simp [low,smul_add],← smul_add,smul_eq_C_mul]
    exact dvd_mul_of_dvd_right i _

#print axioms divisible

theorem degree_wz (i : Fin 4) : degreeOf i (wz : Poly a b) = 1 := by
  have nx : (xi : Poly a b) ≠ 0 := left_ne_zero_of_mul wz_ne
  have ny : (eta : Poly a b) ≠ 0 := right_ne_zero_of_mul wz_ne
  rw [show (wz : Poly a b) = xi * eta by rfl,degreeOf_mul_eq nx ny]
  unfold xi eta
  have off (j k : Fin 4) (hj : i ≠ j) (hk : i ≠ k) :
      degreeOf i (X j + X k : Poly a b) = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact (degreeOf_add_le _ _ _).trans (by simp [degreeOf_X_of_ne,hj,hk])
  have on' (i j : Fin 4) (hj : i ≠ j) :
      degreeOf i (X i + X j : Poly a b) = 1 := by
    have lt : degreeOf i (X j : Poly a b) < degreeOf i (X i : Poly a b) := by
      rw [degreeOf_X_of_ne (by grind),degreeOf_X_self]; decide
    rw [degreeOf_add_eq_of_degreeOf_lt lt,degreeOf_X_self]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  rcases hi with rfl|rfl|rfl|rfl
  · rw [on' 0 2 (by decide),off 1 3 (by decide) (by decide)]
  · rw [on' 1 3 (by decide),off 0 2 (by decide) (by decide)]
  · rw [add_comm (X 0),on' 2 0 (by decide),off 1 3 (by decide) (by decide)]
  · rw [add_comm (X 1),on' 3 1 (by decide),off 0 2 (by decide) (by decide)]

theorem quotient_bound (h : wz*f ∈ span a b P) (m : Fin 4 →₀ ℕ) (hm : m ∈ f.support)
    (i : Fin 4) (k : ℕ) (bound : ∀ n : Fin 4 →₀ ℕ,
      P (n 0) (n 1) (n 2) (n 3) → n i ≤ k) : m i < k := by
  have nf : f ≠ 0 := by rintro rfl; simp at hm
  have d : degreeOf i (wz*f) ≤ k :=
    degreeOf_le_iff.mpr fun n hn => bound n (span_iff.mp h _ hn)
  rw [degreeOf_mul_eq wz_ne nf,degree_wz] at d
  have := degreeOf_le_iff.mp (le_refl (degreeOf i f)) m hm
  omega


def quot (f : Poly a b) := (divisible f).choose

theorem quot_eq (f : Poly a b) : wz * quot f = f + low f :=
  (divisible f).choose_spec.symm

theorem quot_zero : quot (0 : Poly a b) = 0 := by
  apply mul_left_cancel₀ wz_ne
  simp [quot_eq,low]


theorem double_dvd (hx : xi ∣ f) (hy : eta ∣ f) : wz ∣ f := by
  have px0 : px (a-1) f = 0 := by obtain ⟨g,rfl⟩ := hx; exact px_xi _ _
  have py0 : py (b-1) f = 0 := by obtain ⟨g,rfl⟩ := hy; exact py_eta _ _
  simpa only [low,px0,py0,map_zero,add_zero] using divisible f

theorem rev_twice (f : Poly a b) :
    rev (f + rev f) = f + rev f := by
  rw [rev,map_add,← rev,← rev,rev_rev,add_comm]

theorem rev_prod (f : Poly a b) : rev (wz*f) = wz * rev f := by
  rw [rev,map_mul,← rev,rev_wz]; rfl


theorem shift_mem {x y s t : ℕ} (hf : f ∈ span a b P)
    (h : ∀ i j k l, P i j k l → Q (x+i) (y+j) (s+k) (t+l)) :
    mono x y s t * f ∈ span a b Q := by
  apply span_map (LinearMap.mul (K a b) _ (mono x y s t)) hf
  intro i j k l p
  change mono x y s t * mono i j k l ∈ _
  rw [mono_mul]; exact mono_mem (h _ _ _ _ p)


theorem xi_mem : (xi : Poly a b) ∈ span a b (fun x y s t => x+s=1 ∧ y+t=0) := by
  rw [show (xi : Poly a b) = mono 1 0 0 0 + mono 0 0 1 0 by simp [xi,mono]]
  exact Submodule.add_mem _ (mono_mem (by decide)) (mono_mem (by decide))


theorem span_test {G : B1 a b} (h : f ∈ span a b P)
    (k : ∀ x y s t, P x y s t → M G (g * mono x y s t) = 0) :
    M G (g*f) = 0 := by
  induction h using Submodule.span_induction with
  | mem f m => obtain ⟨x,y,s,t,p,rfl⟩ := m; exact k _ _ _ _ p
  | zero => simp
  | add _ _ _ _ i j => rw [mul_add,map_add,i,j,add_zero]
  | smul c _ _ i => rw [mul_smul_comm,map_smul,i,smul_zero]


end
end Harborth.TwoEven47.Inject
