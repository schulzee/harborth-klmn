import EvenStage

/-! The original-support even and odd systems of #202, §1. The same field
may contain all nodes, including the deleted node. Choosing the paths to
the surviving vertices in the subgraph makes the lift restrict directly.
No coalescence of row labels is necessary for this comparison. -/
namespace Harborth.EvenStage
open Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] {m n a d L : ℕ}

/-- A slot stores exponents of u and s. Keep one of the two orientations
for alternating monomials. -/
abbrev Slot (a d L : ℕ) := Fin (d+L) × Fin (a+L)

abbrev Atom (a d L : ℕ) := {t : Slot a d L × Slot a d L //
  let f := (t.1.1.val : ℤ)
  let e := (t.1.2.val : ℤ)
  let g := (t.2.1.val : ℤ)
  let h := (t.2.2.val : ℤ)
  (f < g ∨ (f = g ∧ e < h)) ∧ orig a d L (f-d+1) (e-a+1) (g-d+1) (h-a+1)}

open scoped Classical in
noncomputable instance atomFinite : Fintype (Atom a d L) := by unfold Atom; infer_instance

def term (t : Slot a d L) (u s : K) := u ^ t.1.val * s ^ t.2.val

def alt (t : Atom a d L) (u s v y : K) :=
  term t.val.1 u s * term t.val.2 v y - term t.val.2 u s * term t.val.1 v y

abbrev Coeff (K : Type) (a d L : ℕ) := Atom a d L → K

def eval (J : Coeff K a d L) (u s v y : K) :=
  ∑ t, J t * alt t u s v y

lemma eval_add (J I : Coeff K a d L) (u s v y : K) :
    eval (J+I) u s v y = eval J u s v y + eval I u s v y := by
  simp [eval,add_mul,Finset.sum_add_distrib]

lemma eval_smul (c : K) (J : Coeff K a d L) (u s v y : K) :
    eval (c • J) u s v y = c * eval J u s v y := by
  simp [eval,mul_assoc,Finset.mul_sum]

/-- The last two fields are R(pi,qj) and the path lift φ_p(qj)+φ_i(qj).
We allow arbitrary values, since deletion uses no B1 axiom. -/
structure Data (K : Type) (m n : ℕ) where
  x : Fin m → K
  u : Fin n → K
  hx : Function.Injective x
  hu : Function.Injective u
  bit : Fin m → Fin n → Fin m → Fin n → Bool
  lift : Fin m → Fin n → Fin m → Fin n → K

namespace Data
variable (D : Data K m n)
def strip (J : Coeff K a d L) (r t : ℕ) (p q : Fin m) :=
  ∑ i, ∑ j, lagrangeWeight D.u i * lagrangeWeight D.u j * D.lift p i q j *
    (D.u i - D.u j) * (D.x p - D.x q) * D.u i ^ r * D.u j ^ t *
    eval J (D.u i) (D.x p) (D.u j) (D.x q)

def key (J : Coeff K a d L) (r t k l : ℕ) := moment D.x (D.strip J r t) k l

lemma key_add (J I : Coeff K a d L) (r t k l : ℕ) :
    D.key (J+I) r t k l = D.key J r t k l + D.key I r t k l := by
  simp only [key,moment,strip,eval_add,mul_add,Finset.sum_add_distrib]

lemma key_smul (c : K) (J : Coeff K a d L) (r t k l : ℕ) :
    D.key (c • J) r t k l = c * D.key J r t k l := by
  simp only [key,moment,strip,eval_smul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

def Cross (J : Coeff K a d L) :=
  ∀ p i q j, p ≠ q → i ≠ j → D.bit p i q j = true →
    eval J (D.u i) (D.x p) (D.u j) (D.x q) = 0

/-- b=0 for the even problem; b=1 for the odd problem. -/
def Keys (b : ℕ) (J : Coeff K a d L) :=
  ∀ c, c ≤ L → ∀ r t k l : ℕ, r+c < d → t < d+c → k+c < a+b → l < a+b+c →
    D.key J r t k l = 0

def space (a d L b : ℕ) : Submodule K (Coeff K a d L) where
  carrier := {J | D.Cross J ∧ D.Keys b J}
  zero_mem' := by
    constructor
    · unfold Cross; intros; simp [eval]
    · unfold Keys; intros; simp [key,moment,strip,eval]
  add_mem' := by
    rintro J I ⟨A,B⟩ ⟨C,E⟩
    constructor
    · intro p i q j h g z; rw [eval_add,A p i q j h g z,C p i q j h g z,zero_add]
    · intro c hc r t k l hr ht hk hl
      rw [key_add,B c hc r t k l hr ht hk hl,E c hc r t k l hr ht hk hl,zero_add]
  smul_mem' := by
    rintro c J ⟨A,B⟩
    constructor
    · intro p i q j h g z; rw [eval_smul,A p i q j h g z,mul_zero]
    · intro e he r t k l hr ht hk hl
      rw [key_smul,B e he r t k l hr ht hk hl,mul_zero]

variable (T : Data K (m+1) n) (p : Fin (m+1))

def remove : Data K m n where
  x := T.x ∘ p.succAbove
  u := T.u
  hx := T.hx.comp Fin.succAbove_right_injective
  hu := T.hu
  bit i u j v := T.bit (p.succAbove i) u (p.succAbove j) v
  lift i u j v := T.lift (p.succAbove i) u (p.succAbove j) v

theorem key_remove (J : Coeff K a d L) (r t k l : ℕ) :
    (T.remove p).key J r t k l = T.key J r t (k+1) (l+1) -
      T.x p * T.key J r t k (l+1) - T.x p * T.key J r t (k+1) l +
      T.x p ^ 2 * T.key J r t k l :=
  moment_del T.x T.hx p (T.strip J r t) k l

theorem deletion : T.space a d L 1 ≤ (T.remove p).space a d L 0 := by
  rintro J ⟨cross,keys⟩
  constructor
  · intro i u j v ne uv h
    exact cross _ _ _ _ (Fin.succAbove_right_injective.ne ne) uv h
  · intro c hc r t k l hr ht hk hl
    have z := keys c hc r t
    rw [key_remove,z (k+1) (l+1) hr ht (by omega) (by omega),
      z k (l+1) hr ht (by omega) (by omega),z (k+1) l hr ht (by omega) (by omega),
      z k l hr ht (by omega) (by omega)]
    simp

theorem corollaryD (T : Data K (2*a+1) (2*d)) (p : Fin (2*a+1)) (L : ℕ) :
    Module.finrank K (T.space a d L 1) ≤ Module.finrank K ((T.remove p).space a d L 0) :=
  Submodule.finrank_mono (deletion T p)

theorem odd_zero (T : Data K (2*a+1) (2*d)) (p : Fin (2*a+1))
    (h : (T.remove p).space a d L 0 = ⊥) : T.space a d L 1 = ⊥ :=
  le_bot_iff.mp ((deletion T p).trans h.le)

#print axioms key_remove
#print axioms corollaryD
#print axioms odd_zero
end Data
end
end Harborth.EvenStage
