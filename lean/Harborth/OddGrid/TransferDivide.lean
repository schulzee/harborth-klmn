import Harborth.OneGrid.Systems.Systems
import Harborth.OneGrid.Systems.Mask

/-!
# Injectivity for an odd grid: TransferDivide
Paper: Section `sec:odd`, Proposition `prop:inj`.
Parts: TransferSpan, TransferSupport, TransferProject, TransferBounds, TransferTrim, TransferTests,
TransferOrder, TransferDivide, Half. Last result: `half_central`.
-/

/-! ### TransferSpan -/
section
namespace Harborth.OddGrid.Slot
open MvPolynomial
noncomputable section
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

end
end Harborth.OddGrid.Slot
end

/-! ### TransferSupport -/
section
namespace Harborth.OddGrid.Slot
open MvPolynomial
noncomputable section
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
end Harborth.OddGrid.Slot
end

/-! ### TransferProject -/
section
namespace Harborth.OddGrid.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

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

end
end Harborth.OddGrid.Slot.Transfer
end

/-! ### TransferBounds -/
section
namespace Harborth.OddGrid.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

variable {G : B1 a b 1} {S : System a b}

def shape (a b i : ℕ) : Pred := fun x y s t =>
  x+i ≤ a ∧ y+i ≤ b ∧ x<a ∧ y<b ∧ x+s+i < 2*a ∧ y+t+i < 2*b
def trim (a b i : ℕ) : Pred := fun x y s t =>
  x+i ≤ a ∧ y+i ≤ b ∧ s < a ∧ t < b

def e (S : System a b) (i : ℕ) := S.A.e i + S.B.e i

theorem recurs (S : System a b) (i : ℕ) : S.r i = e S i + v * S.r (i+1) := by
  unfold System.r e
  rw [S.A.recurs i,S.B.recurs i,mul_add,add_add_add_comm]

theorem finite (S : System a b) : ∃ n, ∀ i ≥ n, S.r i = 0 := by
  obtain ⟨n,u⟩ := S.A.finite
  obtain ⟨m,w⟩ := S.B.finite
  exact ⟨max n m,fun i h => by rw [System.r,u i (by omega),w i (by omega),add_zero]⟩

theorem backwards (S : System a b) (C : ℕ → Prop) (z : ∀ i, S.r i = 0 → C i)
    (step : ∀ i, C (i+1) → C i) (i : ℕ) : C i := by
  obtain ⟨n,h⟩ := finite S
  suffices ∀ j i, n ≤ i+j → C i from this n i (by omega)
  intro j
  induction j with
  | zero => exact fun i hi => z i (h i (by omega))
  | succ j ih => exact fun i hi => step i (ih (i+1) (by omega))

variable (H : Lift G S ∨ Central G S)
include H
theorem e_mem (i : ℕ) :
    e S i ∈ span a b (fun x y s t => shape a b i x y s t ∧ s ≤ a ∧ t ≤ b) := by
  unfold e
  rcases H with h|h
  · apply Submodule.add_mem
    · exact span_mono (P:=shapeA a b i) (by unfold shapeA shape; intros; omega) (h.dimA i)
    · exact span_mono (P:=shapeB a b i) (by unfold shapeB shape; intros; omega) (h.dimB i)
  · rw [h.dimB,add_zero]
    apply span_mono _ (h.dimA i)
    unfold shape; intros; omega

theorem r_mem (i : ℕ) : S.r i ∈ span a b (shape a b i) := by
  induction i using backwards S with
  | z i hz => rw [hz]; exact Submodule.zero_mem _
  | step i ih =>
    rw [recurs S i]
    refine Submodule.add_mem _ (span_mono (fun _ _ _ _ h => h.1) (e_mem H i)) ?_
    rw [show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
    apply span_map (LinearMap.mul (K a b) _ (mono 0 0 1 1)) ih
    intro x y s t h
    change mono 0 0 1 1 * mono x y s t ∈ _
    rw [mono_mul]
    apply mono_mem
    unfold shape at *; omega

theorem deg_px (hx : xi ∣ S.J) (i : ℕ) : degreeOf 3 (px 0 (S.r i)) ≤ b-1 := by
  induction i with
  | zero =>
    obtain ⟨g,hg⟩ := hx
    have k := congrArg (px 0) hg
    rw [System.J,map_add,px_xi,CharTwo.add_eq_zero] at k
    rw [k]
    have u : px 0 (rev (S.r 0)) ∈ span a b (fun _ _ _ t => t<b) := by
      apply span_map ((px 0).comp (rename flip).toLinearMap) (r_mem H 0)
      intro x y s t h
      change px 0 (rev (mono x y s t)) ∈ _
      rw [rev_mono,px,onMono_apply]
      exact mono_mem h.2.2.2.1
    exact degreeOf_le_iff.mpr fun m hm => Nat.le_sub_one_of_lt (span_iff.mp u m hm)
  | succ i ih =>
    by_cases z : px 0 (S.r (i+1)) = 0
    · simp [z]
    have k : px 0 (e S i) ∈ span a b (fun _ _ _ t => t ≤ b) := by
      apply span_map (px 0) (e_mem H i)
      intro x y s t h
      rw [px,onMono_apply]; exact mono_mem h.2.2
    have l : degreeOf 3 (px 0 (S.r i) + px 0 (e S i)) ≤ b :=
      (degreeOf_add_le _ _ _).trans (max_le (by omega) (degreeOf_le_iff.mpr (span_iff.mp k)))
    rw [recurs S i,map_add,add_right_comm,CharTwo.add_self_eq_zero,zero_add,px_v,
      degreeOf_mul_eq (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) z,
      mul_comm (X 0),degreeOf_mul_X_of_ne _ (by decide),degreeOf_X_self] at l
    omega

theorem deg_py (hy : eta ∣ S.J) (i : ℕ) : degreeOf 2 (py 0 (S.r i)) ≤ a-1 := by
  induction i with
  | zero =>
    obtain ⟨g,hg⟩ := hy
    have k := congrArg (py 0) hg
    rw [System.J,map_add,py_eta,CharTwo.add_eq_zero] at k
    rw [k]
    have u : py 0 (rev (S.r 0)) ∈ span a b (fun _ _ s _ => s<a) := by
      apply span_map ((py 0).comp (rename flip).toLinearMap) (r_mem H 0)
      intro x y s t h
      change py 0 (rev (mono x y s t)) ∈ _
      rw [rev_mono,py,onMono_apply]
      exact mono_mem h.2.2.1
    exact degreeOf_le_iff.mpr fun m hm => Nat.le_sub_one_of_lt (span_iff.mp u m hm)
  | succ i ih =>
    by_cases z : py 0 (S.r (i+1)) = 0
    · simp [z]
    have k : py 0 (e S i) ∈ span a b (fun _ _ s _ => s ≤ a) := by
      apply span_map (py 0) (e_mem H i)
      intro x y s t h
      rw [py,onMono_apply]; exact mono_mem h.2.1
    have l : degreeOf 2 (py 0 (S.r i) + py 0 (e S i)) ≤ a :=
      (degreeOf_add_le _ _ _).trans (max_le (by omega) (degreeOf_le_iff.mpr (span_iff.mp k)))
    rw [recurs S i,map_add,add_right_comm,CharTwo.add_self_eq_zero,zero_add,py_v,
      degreeOf_mul_eq (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) z,
      degreeOf_mul_X_of_ne _ (by decide),degreeOf_X_self] at l
    omega

end
end Harborth.OddGrid.Slot.Transfer
end

/-! ### TransferTrim -/
section
namespace Harborth.OddGrid.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

variable {G : B1 a b 1} {S : System a b}

theorem low_mem (ha : 2 ≤ a) (hb : 2 ≤ b) (H : Lift G S ∨ Central G S)
    (hx : xi ∣ S.J) (hy : eta ∣ S.J) (i : ℕ) :
    low (S.r i) ∈ span a b (trim a b i) := by
  have p : px 0 (S.r i) ∈ span a b (fun x y s _ => s = 0 ∧
      x+i < 2*a ∧ i ≤ a ∧ y+i ≤ b) := by
    apply span_map (px 0) (r_mem H i)
    intro x y s t h
    rw [px,onMono_apply]; apply mono_mem; unfold shape at h; omega
  have p' : px 0 (S.r i) ∈ span a b (fun _ _ _ t => t ≤ b-1) :=
    span_iff.mpr (degreeOf_le_iff.mp (deg_px H hx i))
  have q : py 0 (S.r i) ∈ span a b (fun x y s t => t = 0 ∧
      y+i < 2*b ∧ i ≤ b ∧ x+i ≤ a ∧ x+s+i < 2*a) := by
    apply span_map (py 0) (r_mem H i)
    intro x y s t h
    rw [py,onMono_apply]; apply mono_mem; unfold shape at h; omega
  have q' : py 0 (S.r i) ∈ span a b (fun _ _ s _ => s ≤ a-1) :=
    span_iff.mpr (degreeOf_le_iff.mp (deg_py H hy i))
  have q₂ : py (b-1) (S.r i) ∈ span a b (fun x y s t =>
      trim a b i x y s t ∧ x+s+i < 2*a) := by
    rw [← py_base]
    apply span_map _ (span_both q q')
    intro x y s t h
    rw [py,onMono_apply]; apply mono_mem; unfold trim; omega
  unfold low
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ (span_mono (fun _ _ _ _ h => h.1) q₂)) ?_
  · rw [← px_base]
    apply span_map _ (span_both p p')
    intro x y s t h
    rw [px,onMono_apply]; apply mono_mem; unfold trim; omega
  · apply span_map _ q₂
    intro x y s t h
    rw [px,onMono_apply]; apply mono_mem; unfold trim at *; omega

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

end
end Harborth.OddGrid.Slot.Transfer
end

/-! ### TransferTests -/
section
namespace Harborth.OddGrid.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

variable {G : B1 a b 1} {S : System a b}

def box (a b i : ℕ) : Pred := fun x y s t =>
  x < a+i ∧ s < a ∧ x+s+3 ≤ 2*a+i ∧ y < b+i ∧ t ≤ b ∧
  y+t+2 ≤ 2*b+i ∧ 1 ≤ y+t

def ordinary (a b i : ℕ) : Pred := fun x y s t =>
  x < a+i ∧ y < b+i ∧ s < a ∧ t < b

def PositiveX (G : B1 a b 1) (S : System a b) : Prop :=
  ∀ i x y s t, box a b i x y s t → M G (xi * S.r i * mono x y s t) = 0
def PositiveY (G : B1 a b 1) (S : System a b) : Prop :=
  ∀ i x y s t, box b a i y x t s → M G (eta * S.r i * mono x y s t) = 0

theorem span_test (h : f ∈ span a b P)
    (k : ∀ x y s t, P x y s t → M G (g * mono x y s t) = 0) :
    M G (g*f) = 0 := by
  induction h using Submodule.span_induction with
  | mem f m => obtain ⟨x,y,s,t,p,rfl⟩ := m; exact k _ _ _ _ p
  | zero => simp
  | add _ _ _ _ i j => rw [mul_add,map_add,i,j,add_zero]
  | smul c _ _ i => rw [mul_smul_comm,map_smul,i,smul_zero]

theorem ordinary_test (H : Lift G S ∨ Central G S)
    (hX : PositiveX G S) (hY : PositiveY G S)
    (i : ℕ) : ∀ f ∈ span a b (ordinary a b i), M G (S.r i * f) = 0 := by
  induction i using backwards S with
  | z i hz => simp [hz]
  | step i ih =>
    intro f hf
    rw [recurs S i,add_mul,map_add,free_target G (span_mul (e_mem H i) hf
      (by unfold ordinary; intros; omega)),zero_add]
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
end Harborth.OddGrid.Slot.Transfer
end

/-! ### TransferOrder -/
section
namespace Harborth.OddGrid.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

open Finset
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
end
end Harborth.OddGrid.Slot.Transfer
end

/-! ### TransferDivide -/
section
namespace Harborth.OddGrid.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

variable {G : B1 a b 1} {S : System a b}

def quot (f : Poly a b) := (divisible f).choose

theorem quot_eq (f : Poly a b) : wz * quot f = f + low f :=
  (divisible f).choose_spec.symm

theorem quot_zero : quot (0 : Poly a b) = 0 := by
  apply mul_left_cancel₀ wz_ne
  simp [quot_eq,low]

def divided (S : System a b) : System a b where
  A := {
    e := fun i => quot (S.r i) + v * quot (S.r (i+1))
    r := fun i => quot (S.r i)
    recurs := by intro i; rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
    finite := by
      obtain ⟨n,h⟩ := finite S
      exact ⟨n,fun i hi => by rw [h i hi,quot_zero]⟩ }
  B := {
    e := fun _ => 0
    r := fun _ => 0
    recurs := by simp
    finite := ⟨0,fun _ _ => rfl⟩ }

theorem divided_eq (S : System a b) (i : ℕ) :
    wz * (divided S).A.e i = e S i + low (S.r i) + v * low (S.r (i+1)) := by
  change wz * (quot (S.r i) + v * quot (S.r (i+1))) = _
  rw [mul_add,quot_eq,mul_left_comm wz v,quot_eq,mul_add]
  conv_lhs => enter [1,1]; rw [recurs S i]
  rw [← add_assoc,add_right_comm (e S i),add_assoc (e S i + _),
    CharTwo.add_self_eq_zero,add_zero]

theorem v_shift (h : f ∈ span a b P)
    (k : ∀ x y s t, P x y s t → Q x y (1+s) (1+t)) : v * f ∈ span a b Q := by
  rw [show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
  apply span_map (LinearMap.mul (K a b) _ (mono 0 0 1 1)) h
  intro x y s t p
  change mono 0 0 1 1 * mono x y s t ∈ _
  rw [mono_mul,zero_add,zero_add]
  exact mono_mem (k _ _ _ _ p)

theorem divided_central (ha : 2 ≤ a) (hb : 2 ≤ b) (H : Lift G S ∨ Central G S)
    (hx : xi ∣ S.J) (hy : eta ∣ S.J)
    (hX : PositiveX G S) (hY : PositiveY G S) : Central G (divided S) := by
  have low' := low_mem ha hb H hx hy
  refine ⟨?_,fun _ => rfl,?_⟩
  · intro i
    have src (j : ℕ) : quot (S.r j) ∈ span a b (fun x y _ _ => x+j < a ∧ y+j < b) := by
      have h : wz * quot (S.r j) ∈ span a b (fun x y _ _ => x+j ≤ a ∧ y+j ≤ b) := by
        rw [quot_eq]
        refine Submodule.add_mem _ (span_mono ?_ (r_mem H j)) (span_mono ?_ (low' j))
        · unfold shape; intros; omega
        · unfold trim; intros; omega
      apply span_iff.mpr
      intro m hm
      have x := quotient_bound h m hm 0 (a-j) (by intros; omega)
      have y := quotient_bound h m hm 1 (b-j) (by intros; omega)
      omega
    have h : (divided S).A.e i ∈ span a b (fun x y _ _ => x+i < a ∧ y+i < b) :=
      Submodule.add_mem _ (src i) (v_shift (src (i+1)) (by intros; omega))
    have k : wz * (divided S).A.e i ∈ span a b (fun _ _ s t => s ≤ a ∧ t ≤ b) := by
      rw [divided_eq]
      refine Submodule.add_mem _ (Submodule.add_mem _ (span_mono ?_ (e_mem H i))
        (span_mono ?_ (low' i))) (v_shift (low' (i+1)) ?_)
      · intros; omega
      · unfold trim; intros; omega
      · unfold trim; intros; omega
    apply span_iff.mpr
    intro m hm
    exact ⟨(span_iff.mp h m hm).1,(span_iff.mp h m hm).2,
      quotient_bound k m hm 2 a (fun _ u => u.1),quotient_bound k m hm 3 b (fun _ u => u.2)⟩
  · intro i E hE
    change M G (wz * quot (S.r i) * E) = 0
    rw [quot_eq,add_mul,map_add,ordinary_test H hX hY i E hE,zero_add]
    exact free_target G (span_mul (low' i) hE (by unfold trim; intros; omega))

theorem double_dvd (hx : xi ∣ f) (hy : eta ∣ f) : wz ∣ f := by
  have px0 : px (a-1) f = 0 := by obtain ⟨g,rfl⟩ := hx; exact px_xi _ _
  have py0 : py (b-1) f = 0 := by obtain ⟨g,rfl⟩ := hy; exact py_eta _ _
  simpa only [low,px0,py0,map_zero,add_zero] using divisible f

theorem rev_twice (f : Poly a b) :
    rev (f + rev f) = f + rev f := by
  rw [rev,map_add,← rev,← rev,rev_rev,add_comm]

theorem rev_prod (f : Poly a b) : rev (wz*f) = wz * rev f := by
  rw [rev,map_mul,← rev,rev_wz]; rfl

theorem division (ha : 2 ≤ a) (hb : 2 ≤ b) (H : Lift G S ∨ Central G S)
    (hx : xi ∣ S.J) (hy : eta ∣ S.J)
    (hX : PositiveX G S) (hY : PositiveY G S) : Entry (Next G) S.J := by
  obtain ⟨g,hg⟩ := double_dvd hx hy
  have sym : rev g = g := by
    apply mul_left_cancel₀ wz_ne
    rw [← rev_prod,← hg,System.J,rev_twice]
  let c := g + (divided S).J
  refine ⟨g,hg,divided S,divided_central ha hb H hx hy hX hY,c,?_,?_,?_⟩
  · have l := low_mem ha hb H hx hy 0
    have h : wz*c ∈ span a b (fun x y s t => x ≤ a ∧ y ≤ b ∧ s ≤ a ∧ t ≤ b) := by
      have q : wz * (divided S).r 0 = S.r 0 + low (S.r 0) := by
        change wz * (quot (S.r 0) + 0) = _
        rw [add_zero,quot_eq]
      have id : wz*c = low (S.r 0) + rev (low (S.r 0)) := by
        rw [show c = g + (divided S).J from rfl,mul_add,← hg,System.J,System.J,
          mul_add,← rev_prod,q]
        simp only [rev,map_add]
        rw [add_add_add_comm (S.r 0) (low _),← add_assoc,CharTwo.add_self_eq_zero,zero_add]
      rw [id]
      exact Submodule.add_mem _ (span_mono (by unfold trim; intros; omega) l)
        (span_rev l (by unfold trim; intros; omega))
    apply span_iff.mpr
    intro m hm
    exact ⟨quotient_bound h m hm 0 a (fun _ u => u.1),
      quotient_bound h m hm 1 b (fun _ u => u.2.1),
      quotient_bound h m hm 2 a (fun _ u => u.2.2.1),
      quotient_bound h m hm 3 b (fun _ u => u.2.2.2)⟩
  · unfold c System.J
    rw [rev,map_add,← rev,sym,← rev,rev_twice]
  · unfold c
    rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero]

end
end Harborth.OddGrid.Slot.Transfer
end

/-! ### Half -/
section
namespace Harborth.OddGrid.Slot
open MvPolynomial Transfer
noncomputable section
variable {a b : ℕ}

def pick : Poly a b →ₗ[K a b] Poly a b :=
  onMono fun x y s t => if x<s ∨ (x=s ∧ y<t) then mono x y s t else 0

def unfix : Poly a b →ₗ[K a b] Poly a b :=
  onMono fun x y _ _ => mono (x/2) (y/2) (x/2) (y/2)

def residualPart (f : Poly a b) := f + pick f + rev (pick (rev f))
theorem residual_mono (f : Poly a b) :
    unfix (diag (residualPart f)) = residualPart f := by
  induction f using by_mono with
  | h x y s t =>
    simp only [residualPart,pick,rev_mono,onMono_apply]
    split
    next h =>
      rw [CharTwo.add_self_eq_zero,if_neg (by omega)]
      simp [diag,rev]
    next h =>
      split
      next h' => simp [rev_mono,CharTwo.add_self_eq_zero,diag]
      next h' =>
        have hs : x=s := by omega
        have ht : y=t := by omega
        subst s t
        simp only [show rev (0 : Poly a b) = 0 by simp [rev],add_zero]
        have e : diag (mono x y x y : Poly a b) = mono (x+x) (y+y) 0 0 := by
          simp [diag,mono,rename_X,pow_add]; ring
        rw [e,unfix,onMono_apply,show (x+x)/2=x by omega,show (y+y)/2=y by omega]
  | z => simp [residualPart,diag,rev]
  | add f g i j =>
    have h : residualPart (f+g) = residualPart f + residualPart g := by
      simp only [residualPart,rev,map_add]; ac_rfl
    rw [h,show ∀ f g : Poly a b, diag (f+g) = diag f + diag g from
      fun _ _ => map_add (rename ![0,1,0,1]) _ _,map_add,i,j]
  | scale c f i =>
    simp only [residualPart,rev,diag,map_smul,← smul_add] at *
    rw [i]

theorem diag_rev (f : Poly a b) : diag (rev f) = diag f := by
  unfold diag rev
  rw [rename_rename]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem half_central {f : Poly a b} (h : f ∈ central a b) (s : rev f = f) (d : diag f = 0) :
    ∃ g ∈ central a b, f = g + rev g := by
  have u := residual_mono f
  unfold residualPart at u
  rw [s,show ∀ f g : Poly a b, diag (f+g) = diag f + diag g from
    fun _ _ => map_add (rename ![0,1,0,1]) _ _,diag_rev,
    show diag (f+pick f) = diag f + diag (pick f) from map_add (rename ![0,1,0,1]) _ _,
    d,zero_add,CharTwo.add_self_eq_zero,map_zero,add_assoc] at u
  refine ⟨pick f,?_,CharTwo.add_eq_zero.mp u.symm⟩
  apply span_map pick h
  intro x y s t m
  rw [pick,onMono_apply]
  split
  · exact mono_mem m
  exact Submodule.zero_mem _
end
end Harborth.OddGrid.Slot
end
