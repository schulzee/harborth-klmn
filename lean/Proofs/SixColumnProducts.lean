import SixColumnSupport
namespace Harborth.SixColumn
noncomputable section
variable {K : Type} [Field K] {n a : ℕ} {W : Nodes K n} {J Q C P : Grid n K}

def ProductSupport (a : ℕ) : Pred := fun f g e h =>
  f+g ≤ 8 ∧ e+h+4 ≤ 4*a ∧ e+g ≤ 2*a ∧ f+h ≤ 2*a

lemma Span.product (h : Span W (Support a) J) (k : Span W (Support a) Q) :
    Span W (ProductSupport a) (J*Q) := by
  induction h with
  | atom c f g e l ok =>
    induction k with
    | atom c' f' g' e' l' ok' =>
      rw [show mon W c f g e l * mon W c' f' g' e' l' =
        mon W (c*c') (f+f') (g+g') (e+e') (l+l') by
          funext r t i j; simp only [Pi.mul_apply,mon,pow_add]; ring]
      exact .atom _ _ _ _ _ (by unfold ProductSupport; unfold Support at *; omega)
    | add _ _ x y => rw [mul_add]; exact .add x y
    | zero => rw [mul_zero]; exact .zero
  | add _ _ x y => rw [add_mul]; exact .add x y
  | zero => rw [zero_mul]; exact .zero

def Split (W : Nodes K n) (C P : Grid n K) :=
  ∀ c f g e h, (f+2 ≤ 6 ∧ e+2 ≤ n) ∨ (g+2 ≤ 6 ∧ h+2 ≤ n) →
    total W C (mon W c f g e h) =
    total W P (mon W c f g e h) + total W (flip P) (mon W c f g e h)

lemma test_sum (W : Nodes K n) (P J Q : Grid n K) (p q k l : ℕ) :
    test W P (J+Q) p q k l = test W P J p q k l + test W P Q p q k l := by
  simp only [test,total,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

lemma product_split (hn : n=2*a+1) (sp : Split W C P) (h : Span W (ProductSupport a) J)
    (k l : ℕ) (hk : k+l=1) :
    test W C J 0 1 k l = test W P J 0 1 k l + test W (flip P) J 0 1 k l := by
  induction h with
  | atom c f g e b ok =>
    have eq (X : Grid n K) : test W X (mon W c f g e b) 0 1 k l =
        total W X (mon W c f (g+1) (e+k) (b+l)) := by
      unfold test
      congr 1
      funext r t i j
      simp only [mon,pow_add,pow_zero,pow_one]; ring
    rw [eq,eq,eq]
    exact sp _ _ _ _ _ (by unfold ProductSupport at ok; omega)
  | add _ _ x y => rw [test_sum,test_sum,test_sum,x,y]; ring
  | zero => simp [test,total]

def colVal (W : Nodes K n) (C J : Grid n K) (i : Fin 6) :=
  value W.s (fun r t => C r t i i * W.s r * J r t i i)

lemma col_all_zero (hn : n=2*a+1) (h : Span W (ProductSupport a) J) (i : Fin 6) :
    colVal W 1 J i = 0 := by
  induction h with
  | atom c f g e l ok =>
    have e1 : colVal W 1 (mon W c f g e l) i =
        c * W.u i ^ f * W.u i ^ g *
          (∑ r, wt W.s r * W.s r ^ (e+1)) * ∑ t, wt W.s t * W.s t ^ l := by
      simp only [colVal,value,mon,Pi.one_apply,Finset.mul_sum,Finset.sum_mul,pow_succ]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    unfold ProductSupport at ok
    rw [e1]
    by_cases le : l+2 ≤ n
    · rw [vanish_pow W.hs le,mul_zero]
    rw [vanish_pow W.hs (by omega : e+1+2 ≤ n),mul_zero,zero_mul]
  | add _ _ x y =>
    simpa only [colVal,value,Pi.add_apply,mul_add,Finset.sum_add_distrib,add_zero] using
      congrArg₂ (·+·) x y
  | zero => simp [colVal,value]

def Key (a : ℕ) (W : Nodes K n) (P J : Grid n K) :=
  ∀ b p q k l : ℕ, b ≤ 2 → p+b ≤ 2 → q ≤ 2+b → k+b ≤ a → l ≤ a+b →
    test W P (raise W (shift W J)) p q k l = 0

lemma half_zero (key : Key a W P J) (h : Span W (Half a) Q) :
    total W P (raise W (shift W (J*Q))) = 0 := by
  induction h with
  | atom c f g e l ok =>
    unfold Half Support at ok
    convert congrArg (fun x => c*x)
      (key (g-2) f g e l (by omega) (by omega) (by omega) (by omega) (by omega)) using 1
    · simp only [total,test,raise,shift,mon,Pi.mul_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · simp
  | add _ _ x y =>
    simpa only [total,raise,shift,Pi.add_apply,Pi.mul_apply,mul_add,Finset.sum_add_distrib,
      add_zero] using congrArg₂ (·+·) x y
  | zero => simp [total,raise,shift]
end
end Harborth.SixColumn
