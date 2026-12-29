import TwoEven47GridFreeTarget
import TwoEven47GridCount

/-! R95 §§8–11. Untruncated representatives over the grid rational function field. -/
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 (B1 K A s u)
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

#print axioms span_mul
#print axioms span_rev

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

#print axioms span_iff
#print axioms onMono_apply

end
end Harborth.TwoEven47.Inject
