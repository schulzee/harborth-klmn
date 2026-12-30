import Harborth.OneGrid.EvenSpace.Free
import Harborth.OneGrid.EvenSpace.Move

/-!
# Injectivity for an even grid: Inject
Paper: Section `sec:even`, Proposition `prop:inj`.
Parts: InjectPoly, InjectEval, InjectProject, InjectSystem, InjectCore, InjectOrder, InjectStrip,
InjectInduct, InjectDirect, InjectReflected, InjectBounds, .... Last result: `divided_deep`.
-/

/-! ### InjectPoly -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}

abbrev Poly (a b : ℕ) := MvPolynomial (Fin 4) (K a b)

def flip : Fin 4 → Fin 4 := ![2,3,0,1]
def rev (f : Poly a b) : Poly a b := rename flip f
def wz : Poly a b := (X 0 + X 2)*(X 1 + X 3)

theorem rev_rev (f : Poly a b) : rev (rev f) = f := by
  have idf : flip ∘ flip = id := by decide
  rw [rev,rev,rename_rename,idf,rename_id_apply]

theorem rev_wz : rev (wz (a:=a) (b:=b)) = wz := by
  simp [rev,wz,rename_X,flip,add_comm]

theorem wz_degree : 0 < totalDegree (wz (a:=a) (b:=b)) := by
  by_contra! e
  have eq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero e)
  have t := congrArg (aeval (![1,1,0,0] : Fin 4 → K a b)) eq
  have u := congrArg (aeval (![0,0,0,0] : Fin 4 → K a b)) eq
  simp [wz] at t u
  exact one_ne_zero (t.trans u.symm)

theorem wz_ne : (wz : Poly a b) ≠ 0 := by
  intro e
  have h := wz_degree (a:=a) (b:=b)
  simp [e] at h

abbrev Pred := ℕ → ℕ → ℕ → ℕ → Prop
def mono (i j k l : ℕ) : Poly a b := X 0 ^ i * X 1 ^ j * X 2 ^ k * X 3 ^ l
def span (a b : ℕ) (p : Pred) : Submodule (K a b) (Poly a b) :=
  Submodule.span _ {f | ∃ i j k l, p i j k l ∧ f = mono i j k l}
def xi : Poly a b := X 0 + X 2
def eta : Poly a b := X 1 + X 3
def v : Poly a b := X 2 * X 3
def diag (f : Poly a b) : Poly a b := rename ![0,1,0,1] f
def central (a b : ℕ) := span a b fun i j k l => i < a ∧ j < b ∧ k < a ∧ l < b
def four (a b : ℕ) (r s t u : ℕ) := span a b fun i j k l =>
  i+k < r ∧ j+l < s ∧ i+l < t ∧ j+k < u

structure Tail (a b : ℕ) where
  e : ℕ → Poly a b
  r : ℕ → Poly a b
  recurs : ∀ i, r i = e i + v * r (i+1)
  finite : ∃ n, ∀ i ≥ n, r i = 0

variable {a b : ℕ} {P Q R : Pred} {f g : Poly a b}

theorem mono_mem {x y s t : ℕ} (h : P x y s t) :
    (mono x y s t : Poly a b) ∈ span a b P :=
  Submodule.subset_span ⟨x,y,s,t,h,rfl⟩

theorem span_mono (h : ∀ x y s t, P x y s t → Q x y s t) :
    span a b P ≤ span a b Q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,y,s,t,p,rfl⟩
  exact mono_mem (h _ _ _ _ p)

theorem mono_mul (x y s t u v r w : ℕ) :
    (mono x y s t : Poly a b) * mono u v r w = mono (x+u) (y+v) (s+r) (t+w) := by
  simp only [mono,pow_add]; ac_rfl

theorem rev_mono (x y s t : ℕ) :
    rev (mono x y s t : Poly a b) = mono s t x y := by
  simp [rev,flip,mono,rename_X]; ac_rfl

theorem span_mul (hf : f ∈ span a b P) (hg : g ∈ span a b Q)
    (h : ∀ x y s t u v r w, P x y s t → Q u v r w → R (x+u) (y+v) (s+r) (t+w)) :
    f*g ∈ span a b R := by
  induction hf using Submodule.span_induction with
  | mem f m =>
    obtain ⟨x,y,s,t,p,rfl⟩ := m
    induction hg using Submodule.span_induction with
    | mem g n =>
      obtain ⟨u,v,r,w,q,rfl⟩ := n
      rw [mono_mul]; exact mono_mem (h _ _ _ _ _ _ _ _ p q)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ i j => rw [mul_add]; exact Submodule.add_mem _ i j
    | smul c _ _ i => rw [mul_smul_comm]; exact Submodule.smul_mem _ c i
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ i j => rw [add_mul]; exact Submodule.add_mem _ i j
  | smul c _ _ i => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c i

theorem span_rev (hf : f ∈ span a b P)
    (h : ∀ x y s t, P x y s t → Q s t x y) : rev f ∈ span a b Q := by
  induction hf using Submodule.span_induction with
  | mem f m =>
    obtain ⟨x,y,s,t,p,rfl⟩ := m
    rw [rev_mono]; exact mono_mem (h _ _ _ _ p)
  | zero => rw [rev,map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ i j => rw [rev,map_add]; exact Submodule.add_mem _ i j
  | smul c _ _ i => rw [rev,map_smul]; exact Submodule.smul_mem _ c i

variable {a b : ℕ} {P Q : Pred} {f : Poly a b}

def expo (x y s t : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 x + Finsupp.single 1 y + Finsupp.single 2 s + Finsupp.single 3 t

theorem mono_eq (x y s t : ℕ) :
    (mono x y s t : Poly a b) = monomial (expo x y s t) 1 := by
  simp only [mono,expo,X_pow_eq_monomial,monomial_mul,one_mul]

theorem expo_back (m : Fin 4 →₀ ℕ) : expo (m 0) (m 1) (m 2) (m 3) = m := by
  ext i
  fin_cases i <;> simp [expo]

theorem span_iff :
    f ∈ span a b P ↔ ∀ m ∈ f.support, P (m 0) (m 1) (m 2) (m 3) := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem f m =>
      obtain ⟨x,y,s,t,h,rfl⟩ := m
      rw [mono_eq]
      simp [support_monomial,expo,h]
    | zero => simp
    | add _ _ _ _ i j =>
      intro m hm
      rcases Finset.mem_union.mp (support_add hm) with u|u
      · exact i m u
      · exact j m u
    | smul _ _ _ i => exact fun m hm => i m (support_smul hm)
  · intro h
    rw [as_sum f]
    apply Submodule.sum_mem
    intro m hm
    have v := (span a b P).smul_mem (coeff m f) (mono_mem (h m hm))
    rwa [mono_eq,expo_back,smul_monomial,smul_eq_mul,mul_one] at v

theorem span_both (h : f ∈ span a b P) (k : f ∈ span a b Q) :
    f ∈ span a b (fun x y s t => P x y s t ∧ Q x y s t) :=
  span_iff.mpr fun m hm => ⟨span_iff.mp h m hm, span_iff.mp k m hm⟩

theorem span_all (f : Poly a b) : f ∈ span a b (fun _ _ _ _ => True) :=
  span_iff.mpr fun _ _ => trivial

def onMono (T : ℕ → ℕ → ℕ → ℕ → Poly a b) : Poly a b →ₗ[K a b] Poly a b :=
  (basisMonomials (Fin 4) (K a b)).constr (K a b) fun m => T (m 0) (m 1) (m 2) (m 3)

theorem onMono_apply (T : ℕ → ℕ → ℕ → ℕ → Poly a b) (x y s t : ℕ) :
    onMono T (mono x y s t) = T x y s t := by
  rw [mono_eq]
  have h : (monomial (expo x y s t) 1 : Poly a b) =
      (basisMonomials (Fin 4) (K a b)) (expo x y s t) := by rfl
  rw [h,onMono,Module.Basis.constr_basis]
  simp [expo]

theorem span_map (T : Poly a b →ₗ[K a b] Poly a b) (h : f ∈ span a b P)
    (k : ∀ x y s t, P x y s t → T (mono x y s t) ∈ span a b Q) :
    T f ∈ span a b Q := by
  induction h using Submodule.span_induction with
  | mem f m => obtain ⟨x,y,s,t,p,rfl⟩ := m; exact k _ _ _ _ p
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ i j => rw [map_add]; exact Submodule.add_mem _ i j
  | smul c _ _ i => rw [map_smul]; exact Submodule.smul_mem _ c i

end
end Harborth.EvenGrid.Inject
end

/-! ### InjectEval -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}

open Harborth.Common

def tab : Poly a b →ₐ[K a b] Ordered.Slot a b :=
  aeval ![(fun _ p _ _ => s p),(fun q _ _ _ => u q),(fun _ _ _ r => s r),(fun _ _ t _ => u t)]

theorem tab_apply (f : Poly a b) (i : A b) (p : A a) (q : A b) (r : A a) :
    tab f i p q r = aeval ![s p,u i,s r,u q] f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [tab]
  | add f g h k => rw [map_add,map_add,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,h,k]
  | mul_X f j h =>
    rw [map_mul,map_mul,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,h]
    fin_cases j <;> simp [tab]

theorem tab_mono (x y z t : ℕ) :
    tab (mono x y z t : Poly a b) = Ordered.mono ⟨y,x,t,z⟩ := by
  funext i p q r
  rw [tab_apply]
  simp [mono,Ordered.mono]; ring

theorem tab_rev (f : Poly a b) : tab (rev f) = Ordered.rev (tab f) := by
  funext i p q r
  rw [tab_apply,Ordered.rev,tab_apply,rev,aeval_rename]
  have e : ![s p,u i,s r,u q] ∘ flip = (![s r,u q,s p,u i] : Fin 4 → K a b) := by
    funext j;fin_cases j <;> rfl
  rw [e]

theorem tab_wz : tab (wz : Poly a b) = Ordered.wz a b := by
  funext i p q r
  simp [tab_apply,wz,Ordered.wz]

def M (G : B1 a b) : Poly a b →ₗ[K a b] K a b := (Positive.M G).comp tab.toLinearMap
def Vanish (G : B1 a b) (f : Poly a b) := Ordered.Vanish G (tab f)

theorem free_target (G : B1 a b) {f : Poly a b}
    (h : f ∈ span a b (fun _ _ z t => z+1 < 2*a ∧ t+1 < 2*b)) : M G f = 0 := by
  apply LinearMap.mem_ker.mp
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨x,y,z,t,p,rfl⟩
  apply LinearMap.mem_ker.mpr
  change Positive.M G (tab _) = _
  rw [tab_mono]
  exact Positive.free G (by simp only [Path.short]; omega)

end
end Harborth.EvenGrid.Inject
end

/-! ### InjectProject -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K A s u)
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
end Harborth.EvenGrid.Inject
end

/-! ### InjectSystem -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}

variable {G : B1 a b} {T : Tail a b} {f g : Poly a b} {i j : ℕ}

def tbox (a b i : ℕ) : Pred := fun x y s t =>
  s<a ∧ t<b ∧ ((i=0 ∧ x<a ∧ y<b) ∨
    (x+1<a+i ∧ y+1<b+i) ∨ (x+1<a+i ∧ y<b+i ∧ s+1<a) ∨
    (x<a+i ∧ y+1<b+i ∧ t+1<b))

def dim (a b i : ℕ) : Pred := fun x y s t => x+i<a ∧ y+i<b ∧ s<a ∧ t<b

def ordinary (a b i : ℕ) : Pred := fun x y s t => x<a+i ∧ y<b+i ∧ s<a ∧ t<b
def deep (a b : ℕ) := span a b fun x y s t => x+1<a ∧ y+1<b ∧ s+1<a ∧ t+1<b
structure Regular (G : B1 a b) (T : Tail a b) : Prop where
  size : ∀ i, T.e i ∈ span a b (dim a b i)
  van : ∀ i E, E ∈ span a b (tbox a b i) → M G (wz * T.r i * E) = 0

def center (T : Tail a b) (f : Poly a b) := f + (T.r 0 + rev (T.r 0))

structure Strong (G : B1 a b) (T : Tail a b) : Prop where
  size : ∀ i, T.e i ∈ span a b (dim a b (i+1))
  van : ∀ i E, E ∈ span a b (ordinary a b i) → M G (wz * T.r i * E) = 0

theorem Strong.reg (h : Strong G T) : Regular G T :=
  ⟨fun i => span_mono (by unfold dim; intros; omega) (h.size i),
    fun i E k => h.van _ _ (span_mono (by unfold tbox ordinary; intros; omega) k)⟩

def box (a b i : ℕ) : Pred := fun x y s t =>
  x+1 < a+i ∧ s < a ∧ y < b+i ∧ t ≤ b ∧ y+t+2 ≤ 2*b+i ∧ 1 ≤ y+t ∧ 1 ≤ i

def PositiveX (G : B1 a b) (T : Tail a b) : Prop :=
  ∀ i x y s t, box a b i x y s t → M G (xi * T.r i * mono x y s t) = 0
def PositiveY (G : B1 a b) (T : Tail a b) : Prop :=
  ∀ i x y s t, box b a i y x t s → M G (eta * T.r i * mono x y s t) = 0

theorem backwards (S : Tail a b) (C : ℕ → Prop) (z : ∀ i, S.r i = 0 → C i)
    (step : ∀ i, C (i+1) → C i) (i : ℕ) : C i := by
  obtain ⟨n,h⟩ := S.finite
  suffices ∀ j i, n ≤ i+j → C i from this n i (by omega)
  intro j
  induction j with
  | zero => exact fun i hi => z i (h i (by omega))
  | succ j ih => exact fun i hi => step i (ih (i+1) (by omega))

def grade (a b i : ℕ) : Pred := fun x y s t =>
  ∃ d, x+i+d<a ∧ y+i+d<b ∧ s<a+d ∧ t<b+d ∧ d ≤ s ∧ d ≤ t

theorem r_mem (h : Regular G T) (i : ℕ) :
    T.r i ∈ span a b (grade a b i) := by
  induction i using backwards T with
  | z i hz => rw [hz]; exact Submodule.zero_mem _
  | step i ih =>
    rw [T.recurs i,show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
    refine Submodule.add_mem _ (span_mono ?_ (h.size i)) (shift_mem ih ?_)
    · intro x y s t k; unfold dim at k; exact ⟨0,by omega⟩
    · rintro x y s t ⟨d,k⟩; exact ⟨d+1,by omega⟩

theorem stop (h : Regular G T) {i : ℕ} (hi : a ≤ i) : T.r i = 0 := by
  by_contra nz
  obtain ⟨n,hn⟩ := support_nonempty.mpr nz
  obtain ⟨d,k⟩ := span_iff.mp (r_mem h i) n hn
  omega

def shift (T : Tail a b) (j : ℕ) : Poly a b :=
  if j = 0 then T.r 0 else
  ∑ l ∈ Ico j (a+b+1), (l-1).choose (j-1) • (mono (l-j) l 0 0 * T.r l)

@[simp] theorem shift_zero (T : Tail a b) : shift T 0 = T.r 0 := by simp [shift]

def DoneX (G : B1 a b) (T : Tail a b) (J : Poly a b) : Prop :=
  eta ∣ J ∧ ∀ j, 0 < j → ∀ e ≤ a, ∀ g < a, ∀ h ≤ b, ∀ y < b,
    M G ((mono e y g h + mono g y e h) * shift T j) = 0

end
end Harborth.EvenGrid.Inject
end

/-! ### InjectCore -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}

structure Core (G : B1 a b) (T : Tail a b) (J : Poly a b) extends Regular G T where
  cen : center T J ∈ central a b
  sym : rev J = J
  vanJ : Vanish G J

structure Next (G : B1 a b) (T : Tail a b) (J : Poly a b) extends Strong G T where
  cen : center T J ∈ deep a b
  sym : rev J = J
  vanJ : Vanish G J

end
end Harborth.EvenGrid.Inject
end

/-! ### InjectOrder -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
structure Index where
  i : ℕ
  x : ℕ
  y : ℕ
  s : ℕ
  t : ℕ

namespace Index
def n (p : Index) := p.y+p.t
def D (a : ℕ) (p : Index) := 2*a+p.i-(p.x+p.s+2)
def ok (a b : ℕ) (p : Index) := box a b p.i p.x p.y p.s p.t
def weight (a : ℕ) (p : Index) := if p.i ≤ p.n then p.D a else min (p.D a) p.i
def stage (N : ℕ) (p : Index) := if p.i ≤ p.n+1 then N else p.n
def rank (a : ℕ) (p : Index) := if p.i ≤ p.n+1 then p.weight a else 0

theorem maximize {U : Type} {V : U → Prop} (r : U → ℕ) (h : ∃ p, V p)
    (N : ℕ) (b : ∀ p, V p → r p ≤ N) :
    ∃ p, V p ∧ ∀ q, V q → r q ≤ r p := by
  classical
  let T := (range (N+1)).filter (fun k => ∃ p, V p ∧ r p = k)
  have mem (p) (hp : V p) : r p ∈ T :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (b p hp)),p,hp,rfl⟩
  obtain ⟨u,hu⟩ := h
  have ne : T.Nonempty := ⟨_,mem u hu⟩
  obtain ⟨p,hp,e⟩ := (mem_filter.mp (max'_mem T ne)).2
  exact ⟨p,hp,fun q hq => by rw [e]; exact le_max' T _ (mem q hq)⟩

def Prior (a N : ℕ) (p q : Index) : Prop :=
  q.stage N > p.stage N ∨
    (q.stage N = p.stage N ∧ (q.rank a > p.rank a ∨
      (q.rank a = p.rank a ∧ (q.i > p.i ∨ (q.i = p.i ∧ q.s < p.s)))))

theorem top {V : Index → Prop} (h : ∃ p, V p)
    (a N : ℕ) (b : ∀ p, V p → p.i < N ∧ p.s < a) :
    ∃ p, V p ∧ ∀ q, Prior a N p q → ¬ V q := by
  obtain ⟨u,hu,mu⟩ := maximize (stage N) h N (by
    intro p hp; have := b p hp; unfold stage; split <;> omega)
  let U := fun p => V p ∧ stage N p = stage N u
  obtain ⟨v,hv,mv⟩ := maximize (rank a) (V:=U) ⟨u,hu,rfl⟩ (2*a+N) (by
    intro p hp; have := b p hp.1; unfold rank weight D; split_ifs <;> omega)
  let W := fun p => U p ∧ rank a p = rank a v
  obtain ⟨w,hw,mw⟩ := maximize i (V:=W) ⟨v,hv,rfl⟩ N (by
    intro p hp; exact (b p hp.1.1).1.le)
  let Z := fun p => W p ∧ p.i = w.i
  obtain ⟨z,hz,mz⟩ := maximize (fun p => a-p.s) (V:=Z) ⟨w,hw,rfl⟩ a
    (fun p _ => Nat.sub_le _ _)
  obtain ⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩ := hz
  refine ⟨z,h₀,?_⟩
  intro q prior hq
  rcases prior with lt|⟨e,lt|⟨f,lt|⟨g,lt⟩⟩⟩
  · have := mu q hq; omega
  · have := mv q ⟨hq,e.trans h₁⟩; omega
  · have := mw q ⟨⟨hq,e.trans h₁⟩,f.trans h₂⟩; omega
  · have := mz q ⟨⟨⟨hq,e.trans h₁⟩,f.trans h₂⟩,g.trans h₃⟩
    have := (b z h₀).2
    omega

theorem prior_shift {p q : Index} {a N : ℕ} (h : p.i < N)
    (hi : q.i = p.i+1) (hn : q.n = p.n+1) (hd : q.D a = p.D a) :
    Prior a N p q := by
  unfold Prior stage rank weight
  split_ifs <;> omega

theorem prior_diag {p q : Index} {a N : ℕ}
    (hi : p.i ≤ p.n) (hk : p.i ≤ q.i) (hn : q.n+p.i = p.n+q.i)
    (hd : q.D a = p.D a) (hs : p.i = q.i → q.s < p.s) : Prior a N p q := by
  unfold Prior stage rank weight
  split_ifs <;> omega

theorem prior_row {p q : Index} {a N : ℕ}
    (hi : q.i = p.i) (hn : q.n = p.n) (hd : q.D a = p.D a)
    (hs : q.s < p.s) : Prior a N p q := by
  unfold Prior stage rank weight
  rw [hi,hn,hd]
  simp [hs]

end Index
open Index
variable {G : B1 a b} {S : Tail a b}
def phi (G : B1 a b) (S : Tail a b) (p : Index) :=
  M G (xi*S.r p.i * mono p.x p.y p.s p.t)

theorem adjacent (H : Regular G S) {i x y s t : ℕ}
    (h : tbox a b i x y s t) :
    phi G S ⟨i,x,y+1,s,t⟩ = phi G S ⟨i,x,y,s,t+1⟩ := by
  apply CharTwo.add_eq_zero.mp
  unfold phi
  rw [← map_add]
  convert H.van i _ (mono_mem h) using 2
  simp only [mono,pow_succ,wz,xi]; ring

theorem relocate (H : Regular G S) {i x y s t u v : ℕ}
    (h : box a b i x y s t) (hu : u < b+i) (hv : v ≤ b) (he : y+t=u+v) :
    phi G S ⟨i,x,y,s,t⟩ = phi G S ⟨i,x,u,s,v⟩ := by
  have aux : ∀ d y t u v, box a b i x y s t → u < b+i → v ≤ b → y+t=u+v → y+d=u →
      phi G S ⟨i,x,y,s,t⟩ = phi G S ⟨i,x,u,s,v⟩ := by
    intro d; induction d with
    | zero => intro y t u v _ _ _ ht hy; rw [show y=u by omega,show t=v by omega]
    | succ d ih =>
      intro y t u v ht hu hv hn hy
      cases t with
      | zero => omega
      | succ t =>
        unfold box at ht
        exact (adjacent H (show tbox a b i x y s t by unfold tbox; omega)).symm.trans
          (ih (y+1) t u v (by unfold box; omega) hu hv (by omega) (by omega))
  rcases le_total y u with l|l
  · exact aux (u-y) y t u v h hu hv he (by omega)
  · unfold box at h
    exact (aux (y-u) u v y t (by unfold box; omega) (by omega) (by omega) he.symm (by omega)).symm

theorem advance (H : Regular G S) {i x y s t : ℕ}
    (h : box a b i x y s t) (hs : s+1 < a) (ht : t < b) :
    phi G S ⟨i,x,y,s,t⟩ = phi G S ⟨i+1,x,y,s+1,t+1⟩ := by
  have k : xi * S.e i * mono x y s t ∈ span a b (fun _ _ s t => s+1 < 2*a ∧ t+1 < 2*b) := by
    have hx : (xi : Poly a b) ∈ span a b (fun _ _ s t => s ≤ 1 ∧ t = 0) := by
      rw [show (xi : Poly a b) = mono 1 0 0 0 + mono 0 0 1 0 by simp [xi,mono]]
      exact Submodule.add_mem _ (mono_mem (by decide)) (mono_mem (by decide))
    have m : xi * S.e i ∈ span a b (fun _ _ s t => s ≤ a ∧ t < b) :=
      span_mul hx (H.size i) (by unfold dim; intros; omega)
    exact span_mul m (mono_mem (P:=fun _ _ r w => r+1 < a ∧ w < b) ⟨hs,ht⟩) (by intros; omega)
  simp only [phi]
  rw [S.recurs i,mul_add,add_mul,map_add,free_target G k,zero_add]
  congr 1
  simp only [mono,v,pow_succ]; ring

theorem next_test (hb : 2 ≤ b) (H : Regular G S) {p : Index} (hp : p.ok a b)
    (hs : p.s+1 < a) :
    ∃ q : Index, q.ok a b ∧ q.i = p.i+1 ∧ q.n = p.n+1 ∧ q.D a = p.D a ∧
      phi G S p = phi G S q := by
  obtain ⟨i,x,y,s,t⟩ := p
  simp only [ok,box] at hp
  simp only at hs
  let w := min t (b-1)
  let z := y+t-w
  refine ⟨⟨i+1,x,z,s+1,w+1⟩,?_,rfl,?_,?_,?_⟩
  · simp only [ok,box,z,w]; omega
  · simp only [n,z,w]; omega
  · simp only [D]; omega
  · exact (relocate H hp (u:=z) (v:=w) (by unfold z w; omega)
      (by unfold w; omega) (by unfold z w; omega)).trans
        (advance H (by unfold box z w; omega) hs (by unfold w; omega))

end
end Harborth.EvenGrid.Inject
end

/-! ### InjectStrip -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
open Index Finset 
variable {G : B1 a b} {S : Tail a b}

def delta (e g y t : ℕ) : Poly a b := mono e y g t + mono g y e t

theorem delta_step (e g y t : ℕ) :
    (delta (e+1) g y t : Poly a b) =
      xi * mono g y e t + mono 1 0 0 0 * delta e g y t := by
  simp [delta,mono,pow_succ,xi]
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

theorem delta_kill {i e g y t u v : ℕ} (he : g ≤ e)
    (h : ∀ x s, x+s+1 = e+g+u → s < e → u ≤ x → g ≤ s →
      phi G S ⟨i,x,y+v,s,t⟩ = 0) :
    M G (delta e g y t * (mono u v 0 0 * S.r i)) = 0 := by
  induction e,he using Nat.le_induction generalizing u with
  | base => simp [delta,CharTwo.add_self_eq_zero]
  | succ e he ih =>
    rw [delta_step,add_mul,map_add]
    have k := ih (u:=u+1) (by intros; apply h <;> omega)
    have l := h (g+u) e (by omega) (by omega) (by omega) (by omega)
    simp only [phi] at l
    convert congrArg₂ (· + ·) l k using 2
    · congr 1
      simp [mono,pow_add]; ring
    · congr 1
      simp [mono,pow_add]; ring
    · simp

theorem delta_peel {i e g y t u v : ℕ} (he : g ≤ e)
    (h : ∀ x s, x+s = e+g+u → s < e → u < x → g ≤ s →
      phi G S ⟨i,x,y+v,s,t⟩ = 0)
    (z : M G (delta (e+1) g y t * (mono u v 0 0 * S.r i)) = 0) :
    phi G S ⟨i,g+u,y+v,e,t⟩ = 0 := by
  have k := delta_kill (G:=G) (S:=S) (i:=i) (y:=y) (t:=t) (u:=u+1) (v:=v) he
    (by intros; apply h <;> omega)
  rw [delta_step,add_mul,map_add,show mono 1 0 0 0 * delta e g y t *
    (mono u v 0 0 * S.r i) = delta e g y t * (mono (u+1) v 0 0 * S.r i) by
      simp [mono,pow_add]; ring,k,add_zero] at z
  simp only [phi]
  convert z using 2
  simp [mono,pow_add]; ring

theorem shift_diag {J : Poly a b} (H : DoneX G S J) {i g y t : ℕ} (hi : i < a+b+1)
    (iz : 0 < i) (hg : g < a) (hy : y < b) (ht : t ≤ b)
    (kill : ∀ l, i < l → l < a+b+1 →
      M G (delta a g y t * (mono (l-i) l 0 0 * S.r l)) = 0) :
    M G (delta a g y t * (mono 0 i 0 0 * S.r i)) = 0 := by
  have h := H.2 i iz a le_rfl g hg t ht y hy
  change M G (delta a g y t * _) = 0 at h
  simp only [shift,if_neg iz.ne',mul_sum,map_sum,mul_smul_comm,map_nsmul] at h
  rw [sum_eq_single i] at h
  · simpa using h
  · intro l hl ne
    obtain ⟨r,u⟩ := mem_Ico.mp hl
    rw [kill l (by omega) u]; simp
  · intro no
    exact (no (mem_Ico.mpr ⟨le_rfl,hi⟩)).elim

end
end Harborth.EvenGrid.Inject
end

/-! ### InjectInduct -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
open Index 
variable {G : B1 a b} {S : Tail a b}

variable {J : Poly a b}
def high (a b i u v : ℕ) (q : Index) : Prop :=
  q.ok a b ∧ 2*i ≤ q.D a + 2*u ∧ (q.i+1 ≤ q.n ∨ 2*v+1+(q.i-2*i) ≤ q.n)

def Square (G : B1 a b) (S : Tail a b) : Prop :=
  ∀ i u v : ℕ, 2 ≤ i → u < i → 0 < v → v < i →
    (∀ q, high a b i u v q → phi G S q = 0) →
    ∀ g < a, ∀ y < b, ∀ t ≤ b,
    M G (delta a g y t * (mono u v 0 0 * S.r i)) = 0

theorem peel_row {p : Index} {N g y t u v : ℕ} (H : Regular G S)
    (hp : p.ok a b) (hs : p.s+1 = a)
    (ih : ∀ q, q.ok a b → Prior a N p q → phi G S q = 0)
    (hu : u < p.i) (hg : g < a) (hx : g+u = p.x) (hy : y+v < b+p.i)
    (ht : t ≤ b) (hn : y+v+t = p.n)
    (z : M G (delta a g y t * (mono u v 0 0 * S.r p.i)) = 0) :
    phi G S p = 0 := by
  have hp' := hp
  unfold ok box at hp'
  unfold n at hn
  have k := delta_peel (G:=G) (S:=S) (i:=p.i) (e:=p.s) (g:=g) (y:=y) (t:=t)
    (u:=u) (v:=v) (by omega) (by
      intro x s sum sm ux gs
      apply ih
      · simp only [ok,box]; omega
      · refine prior_row rfl ?_ ?_ sm
        · exact hn
        · simp only [D]; omega)
    (by rw [hs]; exact z)
  rw [hx] at k
  exact (relocate H (i:=p.i) (x:=p.x) (s:=p.s) (y:=p.y) (t:=p.t) hp hy ht hn.symm).trans k

theorem case_diag {p : Index} {N : ℕ} (H : Regular G S)
    (h : DoneX G S J) (hp : p.ok a b) (hs : p.s+1 = a)
    (small : p.i < a+b+1) (hx : p.x < a) (hn : p.i ≤ p.n)
    (ih : ∀ q, q.ok a b → Prior a N p q → phi G S q = 0) :
    phi G S p = 0 := by
  let y := min (b-1) (p.n-p.i)
  let t := p.n-p.i-y
  have hp' := hp
  unfold ok box at hp'
  unfold n at hn
  have hy : y < b := by unfold y n; omega
  have ht : t ≤ b := by unfold t y n; omega
  have hz : y+p.i+t = p.n := by unfold t y n; omega
  apply peel_row H hp hs ih (by omega : 0 < p.i) hx (Nat.add_zero _) (by omega) ht hz
  apply shift_diag h small (by omega) hx hy ht
  intro l hi _
  apply delta_kill hx.le
  intro x s sum sm ux gs
  apply ih
  · simp only [ok,box]; unfold n at hz; omega
  · apply prior_diag (by exact hn) hi.le
    · simp only [n]; unfold n at hz; omega
    · simp only [D]; omega
    · simp only; omega

theorem prior_high {a b N : ℕ} {p q : Index} (hp : p.ok a b)
    (hs : p.s+1 = a) (large : ¬ (p.x < a ∧ p.i ≤ p.n))
    (hN : p.i < N) (hq : high a b p.i (p.x-(a-1)) (min (p.i-1) p.n) q) :
    Prior a N p q := by
  obtain ⟨_,d,u⟩ := hq
  unfold ok box at hp
  have pn : 1 ≤ p.n := hp.2.2.2.2.2.1
  have dp : p.D a = a+p.i-1-p.x := by unfold D; omega
  by_cases i : p.i ≤ p.n+1
  · have j : q.i ≤ q.n+1 := by omega
    unfold Prior Index.stage Index.rank
    simp only [if_pos i,if_pos j]
    right
    refine ⟨trivial,Or.inl ?_⟩
    unfold weight
    split_ifs <;> omega
  · left
    unfold Index.stage
    rw [if_neg i]
    split <;> omega

theorem case_square (hb : 2 ≤ b) {p : Index} {N : ℕ} (H : Regular G S)
    (sq : Square G S) (hp : p.ok a b) (hs : p.s+1 = a)
    (large : ¬ (p.x < a ∧ p.i ≤ p.n)) (hN : p.i < N)
    (ih : ∀ q, q.ok a b → Prior a N p q → phi G S q = 0) :
    phi G S p = 0 := by
  let u := p.x-(a-1)
  let v := min (p.i-1) p.n
  let g := min p.x (a-1)
  let y := min (b-1) (p.n-v)
  let t := p.n-v-y
  have hp' := hp
  unfold ok box at hp'
  have pn : 1 ≤ p.n ∧ p.n+2 ≤ 2*b+p.i := by unfold n; omega
  have hi : 2 ≤ p.i := by omega
  have hu : u < p.i := by unfold u; omega
  have hv : 0 < v ∧ v < p.i := by unfold v; omega
  have hg : g < a := by unfold g; omega
  have hy : y < b := by unfold y; omega
  have ht : t ≤ b := by unfold t y v; omega
  have e : y+v+t = p.n := by unfold t y v; omega
  apply peel_row H hp hs ih hu hg (by unfold g u; omega) (by omega) ht e
  exact sq _ _ _ hi hu hv.1 hv.2 (fun q hq =>
    ih q hq.1 (prior_high hp hs large hN hq)) g hg y hy t ht

theorem positive (hb : 2 ≤ b) (H : Regular G S)
    (h : DoneX G S J) (sq : Square G S) : PositiveX G S := by
  intro i x y s t hm
  by_contra nz
  let V := fun p : Index => p.ok a b ∧ phi G S p ≠ 0
  have small : ∀ p, V p → p.i < a+b+1 ∧ p.s < a := by
    intro p hp
    refine ⟨?_,hp.1.2.1⟩
    by_contra! big
    have z : S.r p.i = 0 := stop H (by omega)
    exact hp.2 (by simp [phi,z])
  obtain ⟨p,⟨hp,np⟩,top⟩ := Index.top (V:=V) ⟨⟨i,x,y,s,t⟩,hm,nz⟩ a (a+b+1) small
  obtain ⟨lt,ps⟩ := small p ⟨hp,np⟩
  have ih : ∀ q, q.ok a b → Prior a (a+b+1) p q → phi G S q = 0 :=
    fun q k r => by_contra fun nq => top q r ⟨k,nq⟩
  apply np
  by_cases hs : p.s+1 < a
  · obtain ⟨q,hq,hi,hn,hd,e⟩ := next_test hb H hp hs
    exact e.trans (ih q hq (prior_shift lt hi hn hd))
  by_cases diag : p.x < a ∧ p.i ≤ p.n
  · exact case_diag H h hp (by omega) lt diag.1 diag.2 ih
  exact case_square hb H sq hp (by omega) diag lt ih

end
end Harborth.EvenGrid.Inject
end

/-! ### InjectDirect -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
variable {G : B1 a b} {S : Tail a b} {J f : Poly a b} {i u w : ℕ}
theorem mirror {Z : Type} [CommRing Z] [CharP Z 2] (f : ℕ → Z) (i : ℕ)
    (h : ∀ j k, j+k+1 = 2*i → f j = f k) :
    ∑ j ∈ range (2*i), f j = 0 := by
  induction i generalizing f with
  | zero => simp
  | succ i ih =>
    rw [show 2*(i+1) = 2*i+1+1 by omega,sum_range_succ,sum_range_succ',
      ih (fun n => f (n+1)) (by intros; apply h; omega),
      zero_add,h 0 (2*i+1) (by omega),CharTwo.add_self_eq_zero]

theorem center_sum {Z : Type} [CommRing Z] [CharP Z 2] (f : ℕ → Z) (i : ℕ)
    (h : ∀ j k, j+k = 2*i → f j = f k) :
    ∑ j ∈ range (2*i+1), f j = f i := by
  induction i generalizing f with
  | zero => simp
  | succ i ih =>
    rw [show 2*(i+1) = 2*i+1+1 by omega,sum_range_succ,sum_range_succ',
      ih (fun n => f (n+1)) (by intros; apply h; omega),
      add_assoc,h 0 (2*i+2) (by omega),CharTwo.add_self_eq_zero,add_zero]

def pair (S : Tail a b) (j k : ℕ) :=
  S.r j * S.r k

theorem pair_swap (S : Tail a b) (j k : ℕ) : pair S j k = pair S k j := by
  unfold pair; ring

theorem conv (S : Tail a b) (i : ℕ) :
    ∑ j ∈ range (2*i), (pair S (j+1) (2*i-(j+1)) + v * pair S (j+1) (2*i-j)) =
      pair S i i + pair S 0 (2*i) := by
  have h := center_sum (fun k => pair S k (2*i-k)) i (by
    intro j k e; rw [show 2*i-j = k by omega,show 2*i-k = j by omega,pair_swap])
  rw [sum_range_succ',Nat.sub_zero,show 2*i-i=i by omega] at h
  rw [sum_add_distrib,mirror (fun j => v * pair S (j+1) (2*i-j)) i (by
    intro j k e; rw [show 2*i-j=k+1 by omega,show 2*i-k=j+1 by omega,pair_swap]),add_zero]
  rw [← h,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem M_mul_span {P : Pred} (hf : f ∈ span a b P) (g : Poly a b)
    (h : ∀ x y s t, P x y s t → M G (g * mono x y s t) = 0) : M G (g * f) = 0 := by
  induction hf using Submodule.span_induction with
  | mem _ m => obtain ⟨x,y,s,t,k,rfl⟩ := m; exact h x y s t k
  | zero => simp
  | add _ _ _ _ h k => rw [mul_add,map_add,h,k,zero_add]
  | smul c _ _ k => rw [mul_smul_comm,map_smul,k,smul_zero]

def L (u w : ℕ) : Poly a b := mono (2*u) (2*w) 0 1

theorem direct (H : Regular G S) (hu : u < i) (hw : w < i)
    (kill : ∀ q, high a b i u w q → phi G S q = 0) :
    M G (xi * L u w * (S.r i ^ 2)) = M G (xi * L u w * S.r (2*i) * S.r 0) := by
  have k : M G (xi * L u w * (pair S i i + pair S 0 (2*i))) = 0 := by
    rw [← conv,mul_sum,map_sum]
    apply sum_eq_zero
    intro j hj
    have l := mem_range.mp hj
    let n := 2*i-(j+1)
    rw [show 2*i-j=n+1 by unfold n; omega]
    change M G (xi * L u w * (pair S (j+1) n + _)) = _
    rw [show xi * L u w * (pair S (j+1) n + v * pair S (j+1) (n+1)) =
      xi * S.r (j+1) * L u w * S.e n from by
        unfold pair; rw [S.recurs n]; ring_nf; simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]]
    apply M_mul_span (H.size n)
    intro x y s t h
    rw [mul_assoc (xi * _), L,mono_mul]
    apply kill ⟨j+1,_,_,_,_⟩
    unfold dim n at h
    simp only [high,Index.ok,box,Index.D,Index.n]; omega
  rw [mul_add,map_add,CharTwo.add_eq_zero] at k
  rw [sq]
  exact k.trans (by unfold pair; congr 1; ring)

end
end Harborth.EvenGrid.Inject
end

/-! ### InjectReflected -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
variable {G : B1 a b} {S : Tail a b} {J f : Poly a b} {i u w : ℕ}
theorem free_step (H : Regular G S) {i x y s t : ℕ}
    (hs : s+1 < a) (ht : t < b) :
    phi G S ⟨i,x,y,s,t⟩ = phi G S ⟨i+1,x,y,s+1,t+1⟩ := by
  have k : xi * S.e i * mono x y s t ∈ span a b (fun _ _ s t => s+1 < 2*a ∧ t+1 < 2*b) := by
    have hx : (xi : Poly a b) ∈ span a b (fun _ _ s t => s ≤ 1 ∧ t = 0) := by
      rw [show (xi : Poly a b) = mono 1 0 0 0 + mono 0 0 1 0 by simp [xi,mono]]
      exact Submodule.add_mem _ (mono_mem (by decide)) (mono_mem (by decide))
    have m : xi * S.e i ∈ span a b (fun _ _ s t => s ≤ a ∧ t < b) :=
      span_mul hx (H.size i) (by unfold dim; intros; omega)
    exact span_mul m (mono_mem (P:=fun _ _ r w => r+1 < a ∧ w < b) ⟨hs,ht⟩) (by intros; omega)
  simp only [phi]
  rw [S.recurs i,mul_add,add_mul,map_add,free_target G k,zero_add]
  congr 1
  simp only [mono,v,pow_succ]; ring

theorem many_steps (H : Regular G S) {l x y s t j : ℕ}
    (hs : s+j<a) (ht : t+j≤b) :
    phi G S ⟨l,x,y,s,t⟩ = phi G S ⟨l+j,x,y,s+j,t+j⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (ih (by omega) (by omega)).trans
      (free_step H (by omega) (by omega))

theorem other (H : Core G S J) :
    J + S.r 0 ∈ span a b (fun x y s t => grade a b 0 s t x y) := by
  have k : J + S.r 0 = center S J + rev (S.r 0) := by
    rw [center,← add_assoc,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw [k]
  exact Submodule.add_mem _ (span_mono (by intros; exact ⟨0,by omega⟩) H.cen)
    (span_rev (r_mem H.toRegular 0) (by intros; assumption))

theorem second (H : Core G S J) (hu : u < i) (hw : w < i)
    (kill : ∀ q, high a b i u w q → phi G S q = 0) :
    M G (xi * L u w * S.r (2*i) * (J + S.r 0)) = 0 := by
  apply M_mul_span (other H)
  rintro x y s t ⟨d,k⟩
  rw [mul_right_comm xi,mul_assoc (xi * _), L,mono_mul]
  refine (many_steps H.toRegular (l:=2*i) (x:=2*u+x) (y:=2*w+y) (s:=0+s)
    (t:=1+t) (j:=d) (by omega) (by omega)).trans ?_
  apply kill
  simp only [high,Index.ok,box,Index.D,Index.n]; omega

theorem third (H : Core G S J) (hu : u < i) (hw : w < i)
    (kill : ∀ q, high a b i u w q → phi G S q = 0) :
    M G (xi * rev (L u w) * S.r 0 * rev (S.r (2*i))) = 0 := by
  have k : rev (S.r (2*i)) ∈ span a b (fun x y s t => grade a b (2*i) s t x y) :=
    span_rev (r_mem H.toRegular _) (by intros; assumption)
  apply M_mul_span k
  rintro x y s t ⟨d,m⟩
  rw [mul_right_comm xi,mul_assoc (xi * _), L,rev_mono,mono_mul]
  refine (many_steps H.toRegular (l:=0) (x:=0+x) (y:=1+y) (s:=2*u+s)
    (t:=2*w+t) (j:=d+1) (by omega) (by omega)).trans ?_
  apply kill
  simp only [high,Index.ok,box,Index.D,Index.n]; omega

set_option maxHeartbeats 800000 in
theorem last_free (H : Core G S J) (hu : u < i) (hw : w < i) :
    M G (xi * rev (L u w) * (J + S.r 0) * rev (S.r (2*i))) = 0 := by
  apply free_target
  have k : xi * rev (L u w) ∈ span a b (fun _ _ s t => s ≤ 1+2*u ∧ t = 2*w) := by
    rw [mul_comm xi,L,rev_mono]
    apply shift_mem xi_mem; intros; omega
  have m : xi * rev (L u w) * (J + S.r 0) ∈ span a b
      (fun _ _ s t => s ≤ a+2*u ∧ t < b+2*w) :=
    span_mul k (other H) (by rintro _ _ _ _ _ _ _ _ _ ⟨d,h⟩; omega)
  have n : rev (S.r (2*i)) ∈ span a b (fun _ _ s t => s+2*i<a ∧ t+2*i<b) :=
    span_rev (r_mem H.toRegular _) (by rintro _ _ _ _ ⟨d,h⟩; omega)
  exact span_mul m n (by intros; omega)

end
end Harborth.EvenGrid.Inject
end

/-! ### InjectBounds -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
variable {G : B1 a b} {S : Tail a b} {J f : Poly a b} {i u w : ℕ}
theorem deg_px (H : Core G S J) (hx : xi ∣ J) (i : ℕ) : degreeOf 3 (px 0 (S.r i)) ≤ b-1 := by
  induction i with
  | zero =>
    obtain ⟨g,hg⟩ := hx
    have k := congrArg (px 0) hg
    rw [px_xi] at k
    have u : px 0 (J + S.r 0) ∈ span a b (fun _ _ _ t => t<b) := by
      apply span_map (px 0) (other H)
      rintro x y s t ⟨d,k⟩
      rw [px,onMono_apply]; exact mono_mem (by omega)
    rw [map_add,k,zero_add] at u
    exact degreeOf_le_iff.mpr fun m hm => Nat.le_sub_one_of_lt (span_iff.mp u m hm)
  | succ i ih =>
    by_cases z : px 0 (S.r (i+1)) = 0
    · simp [z]
    have k : px 0 (S.e i) ∈ span a b (fun _ _ _ t => t ≤ b) := by
      apply span_map (px 0) (H.size i)
      intro x y s t h
      rw [px,onMono_apply]; exact mono_mem (by unfold dim at h; omega)
    have l : degreeOf 3 (px 0 (S.r i) + px 0 (S.e i)) ≤ b :=
      (degreeOf_add_le _ _ _).trans (max_le (by omega) (degreeOf_le_iff.mpr (span_iff.mp k)))
    rw [S.recurs i,map_add,add_right_comm,CharTwo.add_self_eq_zero,zero_add,px_v,
      degreeOf_mul_eq (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) z,
      mul_comm (X 0),degreeOf_mul_X_of_ne _ (by decide),degreeOf_X_self] at l
    omega

theorem deg_py (H : Core G S J) (hy : eta ∣ J) (i : ℕ) : degreeOf 2 (py 0 (S.r i)) ≤ a-1 := by
  induction i with
  | zero =>
    obtain ⟨g,hg⟩ := hy
    have k := congrArg (py 0) hg
    rw [py_eta] at k
    have u : py 0 (J + S.r 0) ∈ span a b (fun _ _ s _ => s<a) := by
      apply span_map (py 0) (other H)
      rintro x y s t ⟨d,k⟩
      rw [py,onMono_apply]; exact mono_mem (by omega)
    rw [map_add,k,zero_add] at u
    exact degreeOf_le_iff.mpr fun m hm => Nat.le_sub_one_of_lt (span_iff.mp u m hm)
  | succ i ih =>
    by_cases z : py 0 (S.r (i+1)) = 0
    · simp [z]
    have k : py 0 (S.e i) ∈ span a b (fun _ _ s _ => s ≤ a) := by
      apply span_map (py 0) (H.size i)
      intro x y s t h
      rw [py,onMono_apply]; exact mono_mem (by unfold dim at h; omega)
    have l : degreeOf 2 (py 0 (S.r i) + py 0 (S.e i)) ≤ a :=
      (degreeOf_add_le _ _ _).trans (max_le (by omega) (degreeOf_le_iff.mpr (span_iff.mp k)))
    rw [S.recurs i,map_add,add_right_comm,CharTwo.add_self_eq_zero,zero_add,py_v,
      degreeOf_mul_eq (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) z,
      degreeOf_mul_X_of_ne _ (by decide),degreeOf_X_self] at l
    omega

theorem low_mem (ha : 2 ≤ a) (hb : 2 ≤ b) (H : Core G S J)
    (hx : xi ∣ J) (hy : eta ∣ J) (i : ℕ) :
    low (S.r i) ∈ span a b (dim a b i) := by
  have p : px 0 (S.r i) ∈ span a b (fun x y s _ => s = 0 ∧
      x+i+1 < 2*a ∧ i < a ∧ y+i < b) := by
    apply span_map (px 0) (r_mem H.toRegular i)
    intro x y s t h
    rw [px,onMono_apply]; apply mono_mem; obtain ⟨d,h⟩ := h; omega
  have p' : px 0 (S.r i) ∈ span a b (fun _ _ _ t => t ≤ b-1) :=
    span_iff.mpr (degreeOf_le_iff.mp (deg_px H hx i))
  have q : py 0 (S.r i) ∈ span a b (fun x y s t => t = 0 ∧
      y+i+1 < 2*b ∧ i < b ∧ x+i < a ∧ x+s+i+1 < 2*a) := by
    apply span_map (py 0) (r_mem H.toRegular i)
    intro x y s t h
    rw [py,onMono_apply]; apply mono_mem; obtain ⟨d,h⟩ := h; omega
  have q' : py 0 (S.r i) ∈ span a b (fun _ _ s _ => s ≤ a-1) :=
    span_iff.mpr (degreeOf_le_iff.mp (deg_py H hy i))
  have q₂ : py (b-1) (S.r i) ∈ span a b (fun x y s t =>
      dim a b i x y s t ∧ x+s+i+1 < 2*a) := by
    rw [← py_base]
    apply span_map _ (span_both q q')
    intro x y s t h
    rw [py,onMono_apply]; apply mono_mem; unfold dim; omega
  unfold low
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ (span_mono (fun _ _ _ _ h => h.1) q₂)) ?_
  · rw [← px_base]
    apply span_map _ (span_both p p')
    intro x y s t h
    rw [px,onMono_apply]; apply mono_mem; unfold dim; omega
  · apply span_map _ q₂
    intro x y s t h
    rw [px,onMono_apply]; apply mono_mem; unfold dim at *; omega

theorem ordinary_test (H : Regular G S)
    (hX : PositiveX G S) (hY : PositiveY G S)
    (i : ℕ) : ∀ f ∈ span a b (ordinary a b i), M G (S.r i * f) = 0 := by
  induction i using backwards S with
  | z i hz => simp [hz]
  | step i ih =>
    intro f hf
    rw [S.recurs i,add_mul,map_add,free_target G (span_mul (H.size i) hf
      (by unfold ordinary dim; intros; omega)),zero_add]
    refine span_test hf ?_
    intro x y s t p
    unfold ordinary at p
    have h := ih (mono (x+1) (y+1) s t) (mono_mem (by unfold ordinary; omega))
    have k := hX (i+1) x y s (t+1) (by unfold box; omega)
    have l := hY (i+1) (x+1) y s t (by unfold box; omega)
    have id : v * S.r (i+1) * mono x y s t =
        S.r (i+1) * mono (x+1) (y+1) s t +
        xi * S.r (i+1) * mono x y s (t+1) +
        eta * S.r (i+1) * mono (x+1) y s t := by
      simp only [v,mono,xi,eta,pow_succ]
      ring_nf
      simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]
    rw [id,map_add,map_add,h,k,l,add_zero,add_zero]

end
end Harborth.EvenGrid.Inject
end

/-! ### InjectDivide -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
variable {G : B1 a b} {S : Tail a b} {J f : Poly a b} {i u w : ℕ}
variable {P Q : Pred}
def divided (S : Tail a b) : Tail a b where
    e := fun i => quot (S.r i) + v * quot (S.r (i+1))
    r := fun i => quot (S.r i)
    recurs := by intro i; rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
    finite := by
      obtain ⟨n,h⟩ := S.finite
      exact ⟨n,fun i hi => by rw [h i hi,quot_zero]⟩

theorem divided_eq (S : Tail a b) (i : ℕ) :
    wz * (divided S).e i = S.e i + low (S.r i) + v * low (S.r (i+1)) := by
  change wz * (quot (S.r i) + v * quot (S.r (i+1))) = _
  rw [mul_add,quot_eq,mul_left_comm wz v,quot_eq,mul_add]
  conv_lhs => enter [1,1]; rw [S.recurs i]
  rw [← add_assoc,add_right_comm (S.e i),add_assoc (S.e i + _),
    CharTwo.add_self_eq_zero,add_zero]

theorem v_shift (h : f ∈ span a b P)
    (k : ∀ x y s t, P x y s t → Q x y (1+s) (1+t)) : v * f ∈ span a b Q := by
  rw [show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
  apply span_map (LinearMap.mul (K a b) _ (mono 0 0 1 1)) h
  intro x y s t p
  change mono 0 0 1 1 * mono x y s t ∈ _
  rw [mono_mul,zero_add,zero_add]
  exact mono_mem (k _ _ _ _ p)

theorem divided_strong (ha : 2 ≤ a) (hb : 2 ≤ b) (H : Core G S J)
    (hx : xi ∣ J) (hy : eta ∣ J)
    (hX : PositiveX G S) (hY : PositiveY G S) : Strong G (divided S) := by
  have low' := low_mem ha hb H hx hy
  constructor
  · intro i
    have k : wz * (divided S).e i ∈ span a b
        (fun x y s t => x+i<a ∧ y+i<b ∧ s ≤ a ∧ t ≤ b) := by
      rw [divided_eq]
      refine Submodule.add_mem _ (Submodule.add_mem _ (span_mono ?_ (H.size i))
        (span_mono ?_ (low' i))) (v_shift (low' (i+1)) ?_) <;> unfold dim <;> intros <;> omega
    apply span_iff.mpr
    intro m hm
    have x := quotient_bound k m hm 0 (a-1-i) (by intros; omega)
    have y := quotient_bound k m hm 1 (b-1-i) (by intros; omega)
    exact ⟨by omega, by omega,
      quotient_bound k m hm 2 a (fun _ u => u.2.2.1),quotient_bound k m hm 3 b (fun _ u => u.2.2.2)⟩
  · intro i E hE
    change M G (wz * quot (S.r i) * E) = 0
    rw [quot_eq,add_mul,map_add,ordinary_test H.toRegular hX hY i E hE,zero_add]
    exact free_target G (span_mul (low' i) hE (by unfold dim ordinary; intros; omega))

theorem divided_deep (ha : 2 ≤ a) (hb : 2 ≤ b) (H : Core G S J)
    (hx : xi ∣ J) (hy : eta ∣ J) (e : J = wz*f) : center (divided S) f ∈ deep a b := by
  have l := low_mem ha hb H hx hy 0
  have h : wz * center (divided S) f ∈ central a b := by
    have q : wz * (divided S).r 0 = S.r 0 + low (S.r 0) := quot_eq _
    have id : wz * center (divided S) f = center S J + (low (S.r 0) + rev (low (S.r 0))) := by
      rw [center,mul_add,← e,mul_add,← rev_prod,q,center]
      simp only [rev,map_add]
      rw [add_add_add_comm (S.r 0) (low _),add_assoc J]
    rw [id]
    exact Submodule.add_mem _ H.cen (Submodule.add_mem _ (span_mono
      (by unfold dim; intros; omega) l) (span_rev l (by unfold dim; intros; omega)))
  apply span_iff.mpr
  intro m hm
  have x := quotient_bound h m hm 0 (a-1) (by intros; omega)
  have y := quotient_bound h m hm 1 (b-1) (by intros; omega)
  have z := quotient_bound h m hm 2 (a-1) (by intros; omega)
  have t := quotient_bound h m hm 3 (b-1) (by intros; omega)
  omega

end
end Harborth.EvenGrid.Inject
end
