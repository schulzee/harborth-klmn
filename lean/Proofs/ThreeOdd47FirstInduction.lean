import ThreeOdd47FirstDivision

/-! R96 Proposition 8.3. The two local obligations use the current quotient
and only the previously established moments. The degree bound ends the proof. -/
namespace Harborth.ThreeOdd47.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}

def line (H : Lift G S ∨ Central G S) :
    (j : ℕ) → ↥(span a b (bounds a b j))
  | 0 => ⟨py 0 S.J,initial_bound H⟩
  | j+1 => ⟨(divide_bound (line H j).property).choose,
    (divide_bound (line H j).property).choose_spec.1⟩

def term (H : Lift G S ∨ Central G S) (j : ℕ) : Poly a b := (line H j).val

theorem term_zero (H : Lift G S ∨ Central G S) : term H 0 = py 0 S.J := by rw [term,line]

theorem term_succ (H : Lift G S ∨ Central G S) (j : ℕ) :
    term H j + px 0 (term H j) = xi * term H (j+1) := by
  unfold term
  rw [line]
  exact (divide_bound (line H j).property).choose_spec.2

def moment (H : Lift G S ∨ Central G S) (j : ℕ) : Prop :=
  ∀ e ≤ a, ∀ g ≤ a, ∀ h ≤ b, ∀ i ≤ b,
    fold (col G) (term H j * mono g (h+i) e 0) =
    M G ((mono e i g h + mono g i e h) * (shift S.A j + shift S.B j))

structure Valid (H : Lift G S ∨ Central G S) (j : ℕ) : Prop where
  symm : rho (term H j) = term H j
  diag : px 0 (term H j) = 0
  tests : moment H j

theorem Valid.eq {H : Lift G S ∨ Central G S} {j : ℕ} (v : Valid H j) :
    term H j = xi * term H (j+1) := by simpa only [v.diag,add_zero] using term_succ H j

theorem Valid.next_symm {H : Lift G S ∨ Central G S} {j : ℕ} (v : Valid H j) :
    rho (term H (j+1)) = term H (j+1) := by
  apply mul_left_cancel₀ (show (xi : Poly a b) ≠ 0 from left_ne_zero_of_mul wz_ne)
  rw [← rho_xi (a:=a) (b:=b)] -- both factors agree
  rw [← map_mul,rho_xi,← v.eq,v.symm]

theorem base (P : Prepared G S) : Valid P.kind 0 := by
  constructor
  · rw [term_zero,System.J,map_add,py_rev,map_add,rho_rho,add_comm]
  · rw [term_zero,System.J,map_add,py_rev,map_add,px_rho,CharTwo.add_self_eq_zero]
  · intro e he g hg h hh i hi
    rw [term_zero,col_py,shift_zero,shift_zero]
    exact P.startX e he g hg h hh i hi

def Alternation (H : Lift G S ∨ Central G S) : Prop :=
  ∀ j, Valid H j → px 0 (term H (j+1)) = 0

def Square (H : Lift G S ∨ Central G S) (j : ℕ) : Prop :=
  fold (col G) (mono 0 1 1 0 * (term H j)^2) =
    M G (xi * (mono 0 1 0 0 * (shift S.A j)^2 + mono 0 0 0 1 * (shift S.B j)^2))

def Squares (H : Lift G S ∨ Central G S) : Prop :=
  ∀ j, (∀ r ≤ j, Valid H r) → px 0 (term H (j+1)) = 0 → Square H (j+1)

theorem all_valid (P : Prepared G S) (d : Alternation P.kind) (s : Squares P.kind) :
    ∀ j, Valid P.kind j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => exact base P
    | succ j =>
      have v := ih j (by omega)
      have m := d j v
      refine ⟨v.next_symm,m,?_⟩
      intro e he g hg h hh i hi
      rw [derivative_eq (s j (fun r hr => ih r (by omega)) m) e he g hg h hh i hi,
        exchange (basic_shift_B P.kind _) he hg hh hi]

theorem conclude (P : Prepared G S) (d : Alternation P.kind) (s : Squares P.kind) :
    DoneX G S := by
  have v := all_valid P d s
  have nz : ∀ j, term P.kind j = 0 := by
    suffices ∀ n j, 2*a ≤ j+n → term P.kind j = 0 from fun j => this (2*a) j (by omega)
    intro n
    induction n with
    | zero =>
      intro j hj
      have m : term P.kind j ∈ span a b (bounds a b j) := (line P.kind j).property
      by_contra z
      obtain ⟨u,hu⟩ := support_nonempty.mpr z
      have := span_iff.mp m _ hu
      unfold bounds at this; omega
    | succ n ih =>
      intro j hj
      rw [(v j).eq,ih (j+1) (by omega),mul_zero]
  constructor
  · have h := py_dvd S.J
    rw [← term_zero P.kind,nz,add_zero] at h
    exact h
  · intro j e he g hg h hh i hi
    rw [← (v j).tests e he g hg h hh i hi,nz,zero_mul,map_zero]

#print axioms all_valid
#print axioms conclude
end
end Harborth.ThreeOdd47.Slot.First
