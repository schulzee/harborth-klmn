import EvenStageBounds

/-! Card 202, Lemma 5(e). Convert the polynomial restrictions of a
successor to the triangular arrays used in the alternating detector. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Paper1 Harborth.Paper2 Harborth.Two Tri Polynomial
noncomputable section
variable {K : Type} [Field K] {a d N : ℕ} {P : Table K d d}

def pad (g : Tri K (d+1)) : Tri K (2*d) := fun i j =>
  if h : i.val < d+1 ∧ j.val < d+1 then g ⟨i,h.1⟩ ⟨j,h.2⟩ else 0

lemma pad_value (hd : 2 ≤ d) (g : Tri K (d+1)) (u v : K) :
    value (pad g) u v = value g u v := by
  let inj : Fin (d+1) → Fin (2*d) := Fin.castLE (by omega)
  have hi : Function.Injective inj := fun _ _ eq => Fin.ext (congrArg (Fin.val (n:=2*d)) eq)
  symm
  unfold value
  apply Fintype.sum_of_injective inj hi
  · intro i out
    have h : ¬ i.val < d+1 := fun hi => out ⟨⟨_,hi⟩,rfl⟩
    simp [pad,h]
  intro i
  apply Fintype.sum_of_injective inj hi
  · intro j out
    have h : ¬ j.val < d+1 := fun hj => out ⟨⟨_,hj⟩,rfl⟩
    simp [pad,h]
  intro j
  simp [pad,inj,Nat.le_of_lt_succ i.isLt,Nat.le_of_lt_succ j.isLt]

lemma pad_sym {g : Tri K (d+1)} (sym : Sym g) : Sym (pad g) := by
  intro i j
  unfold pad
  split <;> split <;> first | exact sym _ _ | rfl | omega

lemma pad_bound {g : Tri K (d+1)}
    (h : ∀ i j, g i j ≠ 0 → i.val+j.val+2 ≤ 2*d) : Bound (pad g) := by
  intro i j ne
  unfold pad at ne
  split at ne
  · exact h _ _ ne
  contradiction

lemma pad_diag (hd : 2 ≤ d) {g : Tri K (d+1)} (z : ∀ i, pad g i i = 0)
    (i : Fin (d+1)) : g i i = 0 := by
  simpa [pad,Nat.le_of_lt_succ i.isLt] using z ⟨i.val,by omega⟩

def direct (P : Table K d d) (x : K) : Tri K (2*d) := pad (row P x)

lemma direct_value (hd : 2 ≤ d) (P : Table K d d) (x u v : K) :
    value (direct P x) u v = W P u x v x := by
  rw [W_row,direct,pad_value hd]; rfl

lemma restrict_poly (cap : Caps a N P) (s : K) (f g : Fin (d+1)) :
    row P s f g =
    ∑ e : Fin (a+1), ∑ h : Fin (a+1), coeff P f e g h * s^e.val * s^h.val := by
  rw [← cap.at_pair]
  have z := eval₂_at_apply (p:=P f g) (evalRingHom s) X
  have z' := eval₂_at_apply (p:=P f g) (evalRingHom s) (C s)
  simp only [coe_evalRingHom,eval_X,eval_C] at z z'
  exact z.symm.trans z'

lemma direct_sym (cap : Caps a N P) (sym : CoeffSym P) (s : K) : Sym (direct P s) := by
  apply pad_sym
  intro i j
  rw [restrict_poly cap,restrict_poly cap,Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun h _ => by rw [sym i h j e]; ring

lemma direct_bound (cap : Caps a N P) (s : K) : Bound (direct P s) := by
  apply pad_bound
  intro i j ne
  rw [restrict_poly cap] at ne
  obtain ⟨e,_,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  obtain ⟨t,_,z⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (cap i e j t (by intro h; simp [h] at z)).1

theorem alt_of_rows [CharP K 2] (ha : 2 ≤ a) (hd : 2 ≤ d)
    {x : Fin (2*a) → K} {u : Fin (2*d) → K} (hx : Function.Injective x) (hu : Function.Injective u)
    (R : Tournament (Fin (2*a))) (T : Fin (2*a) → Tournament (Fin (2*d)))
    (cap : Caps a N P) (sym : CoeffSym P)
    (z : ∀ b v, value (direct P (x b)) v v = 0) : Alt P := by
  refine ⟨sym,?_⟩
  intro f e
  by_cases he : e < a+1
  · let g : Tri K (a+1) := fun i j => coeff P f i f j
    have sy : Sym (pad g) := pad_sym (fun i j => sym f i f j)
    have bd : Bound (pad g) := by
      apply pad_bound
      intro i j ne
      have h := cap f i f j ne
      omega
    have zero (b) : value (pad g) (x b) (x b) = 0 := by
      rw [pad_value ha]
      change (∑ i : Fin (a+1), ∑ j : Fin (a+1), coeff P f i f j * x b ^ i.val * x b ^ j.val) = 0
      rw [← restrict_poly cap]
      exact pad_diag hd (diagonal_coeff hu (direct_sym cap sym _) (T b) (z b)) f
    exact pad_diag ha (diagonal_coeff hx sy R (diagonal_polynomial hx (by omega) bd zero)) ⟨e,he⟩
  by_contra ne
  have := cap f e f e ne
  omega

#print axioms alt_of_rows
end
end Harborth.EvenStage.OrderOne

