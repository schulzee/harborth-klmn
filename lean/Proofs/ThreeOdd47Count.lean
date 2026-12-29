import ThreeOdd47Divide

/-! The two descents in #270 §15 and the nullity correction of #266 (3).
The initial and iterated divisions are hypotheses here, as are the
specialization dimensions and the exceptional pairing formula. -/
namespace Harborth.ThreeOdd47
open Finset Module LinearMap
noncomputable section
variable {a h n : ℕ} (B : B1 a h n)

def Entry (S : Poly a h → Prop) (f : Poly a h) : Prop :=
  ∃ g : Poly a h, f = wz*g ∧ S g

theorem entry_zero (S : Poly a h → Prop) (c : Closed B S)
    (f : Poly a h) (ent : Entry S f) (hr : rev f = f) (hz : ordered B f = 0) : f = 0 := by
  obtain ⟨g,rfl,hg⟩ := ent
  have symm : rev g = g := by
    apply mul_left_cancel₀ wz_ne
    rw [show rev (wz*g) = wz * rev g by rw [rev,map_mul,← rev,rev_wz]; rfl] at hr
    exact hr
  rw [descent B S c g hg symm (preserve B g hz),mul_zero]

theorem ordered_rev (f : Poly a h) (hz : ordered B f = 0) : ordered B (rev f) = 0 := by
  apply Prod.ext
  · funext z
    exact (rev_at f z.val.1 z.val.2).trans (congrFun (congrArg Prod.snd hz) z)
  · funext z
    exact (rev_at f z.val.2 z.val.1).trans (congrFun (congrArg Prod.fst hz) z)

variable {W U : Type} [AddCommGroup W] [Module (K a h) W] [AddCommGroup U] [Module (K a h) U]
variable (D : W →ₗ[K a h] Poly a h)

structure Division (S : Poly a h → Prop) : Prop where
  direct : Function.Injective D
  step : Closed B S
  first : ∀ i, ordered B (D i) = 0 → Entry S (D i + rev (D i))
  second : ∀ i, ordered B (D i) = 0 → rev (D i) = D i → Entry S (D i)

theorem injective (S : Poly a h → Prop) (hd : Division B D S) :
    Function.Injective ((ordered B).comp D) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro i hi
  have hz : ordered B (D i) = 0 := mem_ker.mp hi
  have z := entry_zero B S hd.step _ (hd.first i hz)
    (by rw [show rev (D i + rev (D i)) = rev (D i) + rev (rev (D i)) from
      map_add (MvPolynomial.rename flip) _ _,rev_rev,add_comm])
    (by rw [map_add,hz,ordered_rev B _ hz,add_zero])
  have hr := (CharTwo.add_eq_zero.mp z).symm
  exact hd.direct ((entry_zero B S hd.step _ (hd.second i hz hr) hr hz).trans (map_zero D).symm)

variable [FiniteDimensional (K a h) W]
variable (v : Fin n) (P : W →ₗ[K a h] U) (L : U →ₗ[K a h] W →ₗ[K a h] K a h)

def defectSum (m : ℕ → ℕ) :=
  ∑ i ∈ range (min a h), ((m (i+1):ℤ) - r B v (i+1))

structure LiftCount (m : ℕ → ℕ) (N : ℕ) : Prop where
  pairing_formula : residual B ((ordered B).comp D) P L
  dimension : finrank (K a h) W = a^2*h^2 + N + ∑ i ∈ range (min a h), m (i+1)
  initial : b0 B v + finrank (K a h) (LinearMap.range P) ≤ (N:ℤ)
  specialize : ∀ i < min a h, r B v (i+1) ≤ m (i+1)

variable {m : ℕ → ℕ} {N : ℕ}

theorem count (hc : LiftCount B D v P L m N) :
    price B v + defectSum B v m ≤
      excess B + finrank (K a h) (ker ((ordered B).comp D)) := by
  have t := rank_defect B _ P L hc.pairing_formula
  rw [hc.dimension] at t
  have tc := (Nat.cast_le (α:=ℤ)).mpr t
  push_cast at tc
  have z := hc.initial
  rw [price,defectSum,sum_sub_distrib,excess]
  omega

theorem cost (hc : LiftCount B D v P L m N)
    (S : Poly a h → Prop) (hd : Division B D S) : price B v ≤ excess B := by
  have t := count B D v P L hc
  rw [LinearMap.ker_eq_bot.mpr (injective B D S hd),finrank_bot] at t
  have z : 0 ≤ defectSum B v m := sum_nonneg fun i hi =>
    sub_nonneg.mpr (Int.ofNat_le.mpr (hc.specialize i (mem_range.mp hi)))
  omega

#print axioms injective
#print axioms count
#print axioms cost
end
end Harborth.ThreeOdd47
