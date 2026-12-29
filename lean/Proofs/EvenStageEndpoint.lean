import EvenStageDerivative

/-! Card 202, Lemma 5(a). The initial endpoint uses the tier-zero keys.
A successor stage instead uses the preceding identity with zero common rows.
The disappearance of the difference is a finite telescoping identity. -/
namespace Harborth.EvenStage
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d : ℕ}

def gap (F : ℕ → ℕ → ℕ → ℕ → K) (k l p q : ℕ) :=
  F p q (k+1) l + F p q k (l+1)

def tierZero (a d : ℕ) (F : ℕ → ℕ → ℕ → ℕ → K) : Prop :=
  ∀ k < a, ∀ l < a, ∀ r < d, ∀ t < d, gap F k l (r+1) t + gap F k l r (t+1) = 0

omit [Field K] [CharP K 2] in
lemma shift_symmetry {H : ℕ → ℕ → K}
    (shift : ∀ r < d, ∀ t < d, H (r+1) t = H r (t+1)) {p q : ℕ}
    (hp : p ≤ d) (hq : q ≤ d) : H p q = H q p := by
  have go (r t c : ℕ) (hr : r+c ≤ d) (ht : t+c ≤ d) : H (r+c) t = H r (t+c) := by
    induction c generalizing t with
    | zero => simp
    | succ c ih =>
      rw [← Nat.add_assoc,shift _ (by omega) _ (by omega),ih _ (by omega) (by omega)]
      congr 1; omega
  rcases le_total q p with h|h
  · simpa [Nat.add_sub_of_le h] using go q q (p-q) (by omega) (by omega)
  · simpa [Nat.add_sub_of_le h] using (go p p (q-p) (by omega) (by omega)).symm

lemma tierZero.symmetric {F : ℕ → ℕ → ℕ → ℕ → K} (hz : tierZero a d F)
    (k l p q : ℕ) (hk : k < a) (hl : l < a) (hp : p ≤ d) (hq : q < d) :
    gap F k l p q = gap F k l q p := by
  apply shift_symmetry _ hp hq.le
  intro r hr t ht
  exact sub_eq_zero.mp (by rw [char2_sub_eq_add]; exact hz k hk l hl r hr t ht)

lemma endpoint {F : ℕ → ℕ → ℕ → ℕ → K} {Z : ℕ → ℕ → ℕ → K}
    (h : ∀ p ≤ d, ∀ q < d, ∀ k ≤ a, ∀ l < a,
      Z p q (k+l) = F p q k l + F q p k l)
    (sym : ∀ k < a, ∀ p ≤ d, ∀ q < d, gap F k (a-1) p q = gap F k (a-1) q p)
    (p q k l : ℕ) (hp : p ≤ d) (hq : q < d) (hk : k ≤ a) (hl : l ≤ a) (sum : k+l < 2*a) :
    Z p q (k+l) = F p q k l + F q p k l := by
  rcases hl.eq_or_lt with e|lt
  · subst l
    have eq := sym k (by omega) p hp q hq
    unfold gap at eq
    rw [Nat.sub_add_cancel (by omega)] at eq
    rw [show k+a=k+1+(a-1) by omega,h p hp q hq _ (by omega) _ (by omega)]
    have s := congrArg (fun v => v + (F p q k a + F q p (k+1) (a-1))) eq
    simp only [← add_assoc,add_assoc (F p q (k+1) (a-1)) (F p q k a),char2_add_self,
      add_zero] at s
    simpa [add_comm,add_left_comm,add_assoc,char2_add_self] using s
  · exact h p hp q hq k hk l lt

theorem generic_initial (a d : ℕ)
    (R : RowArray (GenField (2*a+2*d) (ZMod 2)) (2*a) (2*d))
    (Y : EdgeArray (GenField (2*a+2*d) (ZMod 2)) (2*a) (2*d))
    (e : rawS (rows _ _) (cols _ _) R = initialSquare (rows _ _) (cols _ _) Y)
    (hz : tierZero a d (rawF (rows _ _) (cols _ _) Y))
    (p q k l : ℕ) (hp : p ≤ d) (hq : q < d) (hk : k ≤ a) (hl : l ≤ a) (sum : k+l < 2*a) :
    rawZ (rows _ _) (cols _ _) R p q (k+l) =
      rawF (rows _ _) (cols _ _) Y p q k l + rawF (rows _ _) (cols _ _) Y q p k l := by
  let _ := charP_genField_zmod2 (2*a+2*d)
  refine endpoint ?_ ?_ p q k l hp hq hk hl sum
  · intro r hr t ht f hf g hg
    obtain ⟨A,B⟩ := genericAxes (2*a) (2*d) f g r t
    have hx : Function.Injective (rows (2*a) (2*d)) :=
      (genNodes_injective _ (ZMod 2)).comp (Fin.castAdd_injective _ _)
    have hu : Function.Injective (cols (2*a) (2*d)) :=
      (genNodes_injective _ (ZMod 2)).comp (Fin.natAdd_injective _ _)
    exact initial_derivatives A B hx hu (by omega) (by omega) (by omega) (by omega) R Y e
  · intro f hf r hr t ht
    exact hz.symmetric f (a-1) r t hf (by omega) hr ht

#print axioms generic_initial
end
end Harborth.EvenStage

