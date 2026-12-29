import SixColumnLaws

/-! A finite linear span of grid monomials. Only the four slot-sum
bounds are required. The two difference bounds may be dropped. -/
namespace Harborth.SixColumn
noncomputable section
variable {K : Type} [Field K] {n a : ℕ} {W : Nodes K n} {J : Grid n K}

abbrev Pred := ℕ → ℕ → ℕ → ℕ → Prop
def Support (a : ℕ) : Pred := fun f g e h =>
  f+g ≤ 4 ∧ e+h+2 ≤ 2*a ∧ e+g ≤ a ∧ f+h ≤ a
def Half (a : ℕ) : Pred := fun f g e h => Support a f g e h ∧ f ≤ 2

def mon (W : Nodes K n) (c : K) (f g e h : ℕ) : Grid n K :=
  fun r t i j => c * W.u i ^ f * W.u j ^ g * W.s r ^ e * W.s t ^ h

inductive Span (W : Nodes K n) (S : Pred) : Grid n K → Prop
  | atom (c : K) (f g e h : ℕ) (ok : S f g e h) : Span W S (mon W c f g e h)
  | add {J Q} (h : Span W S J) (k : Span W S Q) : Span W S (J+Q)
  | zero : Span W S 0

lemma Span.weaken {S T : Pred} (h : Span W S J) (imp : ∀ f g e l, S f g e l → T f g e l) :
    Span W T J := by
  induction h with
  | atom c f g e l ok => exact .atom c f g e l (imp _ _ _ _ ok)
  | add _ _ x y => exact .add x y
  | zero => exact .zero

lemma flip_add (A B : Grid n K) : flip (A+B) = flip A + flip B := rfl

lemma Span.transpose {S T : Pred} (h : Span W S J)
    (imp : ∀ f g e l, S f g e l → T g f l e) : Span W T (flip J) := by
  induction h with
  | atom c f g e l ok =>
    rw [show flip (mon W c f g e l) = mon W c g f l e by
      funext r t i j; simp only [flip,mon]; ring]
    exact .atom c g f l e (imp _ _ _ _ ok)
  | add _ _ x y => exact .add x y
  | zero => exact .zero

lemma Span.full (h : Span W (Half a) J) : Span W (Support a) (J+flip J) :=
  .add (h.weaken fun _ _ _ _ ok => ok.1)
    (h.transpose fun f g e l ok => by unfold Half Support at *; omega)

lemma vanish_pow {m : ℕ} {x : Fin m → K} (hx : Function.Injective x)
    {p : ℕ} (hp : p+2 ≤ m) : ∑ i, wt x i * x i ^ p = 0 := by
  rw [wtMoment hx _ (by omega),if_neg (by omega)]

lemma factorM {m : ℕ} {u : Fin m → K} (hu : Function.Injective u)
    (v : Fin m → K) (c : K) (p k : ℕ) (hk : p+k+2 ≤ m)
    (e : ∀ i, v i = c * u i ^ p) : M u (wt u) v k = 0 := by
  convert congrArg (fun x => c * x) (vanish_pow hu hk) using 1
  · simp only [M,e,pow_add,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp

lemma Span.cols (reg : Regular W) (h : Span W (Support a) J) : Cols W J 5 := by
  intro r t p q hp
  rw [reg.1]
  induction h with
  | atom c f g e l ok =>
    unfold Support at ok
    by_cases small : g+q+2 ≤ 6
    · have z (i) : M W.u (wt W.u) (mon W c f g e l r t i) q = 0 := by
        apply factorM W.hu _ (c * W.u i ^ f * W.s r ^ e * W.s t ^ l) g q small
        intro j; unfold mon; ring
      simp only [MM,z]; simp [M]
    rw [← MM_flip]
    have z (j) : M W.u (wt W.u) ((Function.swap (mon W c f g e l r t)) j) p = 0 := by
      apply factorM W.hu _ (c * W.u j ^ g * W.s r ^ e * W.s t ^ l) f p (by omega)
      intro i; simp only [Function.swap,mon]; ring
    simp only [MM,z]; simp [M]
  | add _ _ x y =>
    simpa only [MM,M,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib,add_zero] using
      congrArg₂ (·+·) x y
  | zero => simp [MM,M]

lemma Span.rows (hn : n = 2*a+1) (reg : Regular W) (h : Span W (Support a) J) : Rows W J a := by
  intro t i j k hk
  rw [reg.2]
  induction h with
  | atom c f g e l ok =>
    unfold Support at ok
    apply factorM W.hs _ (c * W.u i ^ f * W.u j ^ g * W.s t ^ l) e k (by omega)
    intro r; unfold mon; ring
  | add _ _ x y =>
    simpa only [M,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib,add_zero] using
      congrArg₂ (·+·) x y
  | zero => simp [M]

lemma Span.top (hn : n = 2*a+1) (reg : Regular W) (h : Span W (Support a) J)
    (t : Fin n) (i j : Fin 6) : M W.s W.c (fun r => J r t i j) a =
        M W.s W.c (fun r => J r t i i) a := by
  rw [reg.2]
  induction h with
  | atom c f g e l ok =>
    unfold Support at ok
    by_cases high : g = 0
    · subst g; simp [mon]
    have z (j) : M W.s (wt W.s) (fun r => mon W c f g e l r t i j) a = 0 := by
      apply factorM W.hs _ (c * W.u i ^ f * W.u j ^ g * W.s t ^ l) e a (by omega)
      intro r; unfold mon; ring
    rw [z,z]
  | add _ _ x y =>
    simpa only [M,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib] using
      congrArg₂ (·+·) x y
  | zero => rfl
end
end Harborth.SixColumn
