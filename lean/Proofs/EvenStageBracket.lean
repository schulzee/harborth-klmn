import EvenStageEleven

/-! Card 202, §4. Endpoint q=d. The even column derivative of b_i u_i
includes the original summand. It cancels on the zero bracket. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d k l : ℕ}
  {x : Fin (2*a) → K} {u : Fin (2*d) → K}

def bracket (x : Fin (2*a) → K) (u : Fin (2*d) → K) (Y : Mask K a d) :=
  ∑ b, ∑ c, ∑ i, (factor x b c + factor x c b) * (lagWt u i * u i) * Y b c i ^ 2

lemma even_column (hu : Function.Injective u) (B : Axis u x d 0)
    (b c : Fin (2*a)) (i : Fin (2*d)) (y : K) :
    B.D ((factor x b c + factor x c b) * (lagWt u i * u i) * y^2) =
      (factor x b c + factor x c b) * (lagWt u i * u i) * y^2 +
      (factor x b c + factor x c b) * (lagWt u i * u i^d * y)^2 := by
  have e : B.D (lagWt u i) = lagWt u i := by
    rw [weight_derivative hu le_rfl B.D B.even,Nat.cast_mul,CharP.cast_eq_zero K 2,
      if_pos rfl,zero_mul,zero_mul,zero_mul,zero_add,one_mul]
  rw [B.D.leibniz,deriv_square,smul_zero,zero_add,B.D.leibniz,map_add,
    factor_constant B.D B.offD,factor_constant B.D B.offD,zero_add,smul_zero,add_zero,
    B.D.leibniz,B.even,e,show u i^(2*d) = (u i^d)^2 by ring]
  simp only [smul_eq_mul]; ring

lemma bracket_diff (hx : Function.Injective x) (hu : Function.Injective u)
    (A : Axis x u k l) (B : Axis u x d 0)
    (Y : Mask K a d) (hz : bracket x u Y = 0)
    (hk : k ≤ a) (hl : l < a) : probe x u Y d k l = probe x u Y d l k := by
  have e := congrArg B.D hz
  simp only [bracket,map_sum,map_zero,even_column hu B,Finset.sum_add_distrib] at e
  unfold bracket at hz
  rw [hz,zero_add] at e
  have z := congrArg (fun t => A.E (A.D t)) e
  simp only [map_sum,map_zero] at z
  apply sub_eq_zero.mp
  rw [char2_sub_eq_add]
  apply square_injective
  rw [zero_pow (by decide : 2 ≠ 0),← z]
  simp only [probe,CharTwo.add_sq,CharTwo.sum_sq,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun i _ => ?_
  rw [add_mul,map_add,map_add,row_diff hx A hk hl,row_diff hx A hk hl]
  unfold powerWeight; ring

def timesRow (x : Fin (2*a) → K) (Y : Mask K a d) (h : ℕ) : Mask K a d :=
  fun b c i => Y b c i * x c ^ h

def timesGap (x : Fin (2*a) → K) (Y : Mask K a d) : Mask K a d :=
  fun b c i => (x b + x c) * Y b c i

lemma extend_probe (hx : Function.Injective x) (hu : Function.Injective u)
    (axes : ∀ m n p q, Axis x u m n × Axis u x p q)
    (Y : Mask K a d) (hz : ∀ h ≤ 1, bracket x u (timesRow x Y h) = 0)
    (hk : k < a) (hl : l ≤ a) : probe x u (timesGap x Y) d k l = 0 := by
  have sym (m n h : ℕ) (hm : m ≤ a) (hn : n ≤ a) (hh : h ≤ 1) :
      probe x u (timesRow x Y h) d m n = probe x u (timesRow x Y h) d n m := by
    rcases lt_trichotomy m n with e|e|e
    · obtain ⟨A,B⟩ := axes n m d 0
      exact (bracket_diff hx hu A B _ (hz h hh) hn (by omega)).symm
    · rw [e]
    · obtain ⟨A,B⟩ := axes m n d 0
      exact bracket_diff hx hu A B _ (hz h hh) hm (by omega)
  have h1 := sym k l 1 hk.le hl le_rfl
  have h0 := sym (k+1) l 0 hk hl (by omega)
  have same : probe x u (timesRow x Y 1) d l k = probe x u (timesRow x Y 0) d l (k+1) := by
    simp only [probe,powerWeight,timesRow]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun i _ => by ring
  trans probe x u (timesRow x Y 1) d k l + probe x u (timesRow x Y 0) d (k+1) l
  · simp only [probe,← Finset.sum_add_distrib,powerWeight,timesRow,timesGap]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun i _ => by ring
  rw [h1,h0,same,char2_add_self]

#print axioms extend_probe
end
end Harborth.EvenStage.OrderOne

