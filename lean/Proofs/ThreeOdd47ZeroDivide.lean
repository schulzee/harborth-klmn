import ThreeOdd47ZeroGoal
import ThreeOdd47TransferSupport
import Mathlib.Combinatorics.Nullstellensatz

/-! R96 §5.3. Split the diagonal equation and the common coefficient. -/
namespace Harborth.ThreeOdd47.Slot.Lim
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 900000

def top : Poly a b →ₗ[K a b] Poly a b :=
  onMono fun i j s t => if t+1 = b then mono i j s 0 else 0

theorem top_mono (i j s t : ℕ) :
    top (mono i j s t : Poly a b) = if t+1 = b then mono i j s 0 else 0 :=
  onMono_apply _ _ _ _ _

private def edgeCoeff : Poly a b →ₗ[K a b] Poly a b :=
  onMono fun i j s t => if t = b then mono i j s 0 else 0

private theorem edge_eta (P : Poly a b)
    (hp : P ∈ span a b (fun i j s t => i < a ∧ j < b ∧ s = 0 ∧ t < b)) :
    edgeCoeff (eta * P) = top P := by
  induction hp using Submodule.span_induction with
  | mem f m =>
    obtain ⟨i,j,s,t,h,rfl⟩ := m
    rw [show (eta : Poly a b) = mono 0 1 0 0 + mono 0 0 0 1 by simp [eta,mono],add_mul]
    simp [mono_mul,edgeCoeff,onMono_apply,top_mono,ne_of_lt h.2.2.2,Nat.add_comm 1 t]
  | zero => simp
  | add _ _ _ _ i j => rw [mul_add,map_add,i,j,map_add]
  | smul c _ _ i => rw [mul_smul_comm,map_smul,i,map_smul]

theorem wide_trim (f : Vec0 a b) (P : Poly a b)
    (hp : P ∈ span a b (fun i j s t => i < a ∧ j < b ∧ s = 0 ∧ t < b))
    (he : lead0 f = eta * P) :
    wide0 f + mono 0 0 a 0 * top P ∈
      span a b (fun i j s t => i < a ∧ j ≤ b ∧ s < a ∧ t = 0) := by
  rw [← edge_eta P hp,← he,wide0,lead0,map_sum,mul_sum,← sum_add_distrib]
  apply Submodule.sum_mem
  intro i _
  rcases lt_trichotomy i.2.2.val b with l|e|g
  · simp [not_le.mpr l,l.le,edgeCoeff,onMono_apply,l.ne]
  · simp [e,edgeCoeff,onMono_apply,mono_mul,CharTwo.add_self_eq_zero]
  · simp only [if_pos g.le,if_neg (not_le.mpr g),map_zero,mul_zero,add_zero]
    exact Submodule.smul_mem _ _ (mono_mem ⟨i.1.isLt,Nat.le_of_lt_succ i.2.1.isLt,by omega,rfl⟩)

#print axioms wide_trim

private def leadShape (a b : ℕ) : Pred :=
  fun i j s t => i < a ∧ j ≤ b ∧ s = 0 ∧ t ≤ b

private theorem lead_mem (f : Vec0 a b) : lead0 f ∈ span a b (leadShape a b) := by
  apply Submodule.sum_mem
  intro i _
  split
  · exact Submodule.smul_mem _ _ (mono_mem ⟨i.1.isLt,Nat.le_of_lt_succ i.2.1.isLt,rfl,by assumption⟩)
  exact Submodule.zero_mem _

private theorem diag_mono0 (i j t : ℕ) :
    diag (mono i j 0 t : Poly a b) = mono i (j+t) 0 0 := by
  simp [mono,diag,rename_X,pow_add,mul_assoc]

private theorem diag_zero (f : Poly a b) (hf : f ∈ span a b (leadShape a b))
    (hz : ∀ p q, atPair (p,q) (p,q) f = 0) : diag f = 0 := by
  classical
  have h : diag f ∈ span a b (fun i j s t => i ≤ 2*a ∧ j ≤ 2*b ∧ s = 0 ∧ t = 0) := by
    apply span_map (rename ![0,1,0,1]).toLinearMap hf
    rintro i j s t ⟨h₁,h₂,rfl,h₄⟩
    change diag (mono i j 0 t) ∈ _
    rw [diag_mono0]
    exact mono_mem ⟨by omega,by omega,rfl,rfl⟩
  let S : Fin 4 → Finset (K a b) := ![univ.image x,univ.image y,{0},{0}]
  apply eq_zero_of_eval_zero_at_prod_finset _ S
  · have bound : ∀ i : Fin 4, degreeOf i (diag f) ≤ ![2*a,2*b,0,0] i := by
      intro i
      apply degreeOf_le_iff.mpr
      intro m hm
      obtain ⟨u,v,w,z⟩ := span_iff.mp h m hm
      fin_cases i <;> simp [u,v,w,z]
    intro i
    apply lt_of_le_of_lt (bound i)
    fin_cases i <;> simp [S,card_image_of_injective _ xin,card_image_of_injective _ yin,O]
  · intro z hz'
    obtain ⟨p,_,hp⟩ := mem_image.mp (show z 0 ∈ univ.image x from hz' 0)
    obtain ⟨q,_,hq⟩ := mem_image.mp (show z 1 ∈ univ.image y from hz' 1)
    have e : z ∘ ![0,1,0,1] = ![x p,y q,x p,y q] := by
      funext i
      fin_cases i <;> simp [hp,hq]
    rw [diag,eval_rename,e,← aeval_eq_eval]
    exact hz p q

private theorem diag_dvd (f : Poly a b) (hf : f ∈ span a b (leadShape a b)) :
    eta ∣ f + diag f := by
  induction hf using Submodule.span_induction with
  | mem f m =>
    obtain ⟨i,j,s,t,⟨_,_,rfl,_⟩,rfl⟩ := m
    rw [diag_mono0]
    have h : eta ∣ (X 3 : Poly a b)^t + X 1^t := by
      rw [eta,add_comm (X 1),← CharTwo.sub_eq_add,← CharTwo.sub_eq_add]
      exact sub_dvd_pow_sub_pow _ _ _
    convert dvd_mul_of_dvd_right h (X 0 ^ i * X 1 ^ j) using 1
    simp [mono,pow_add,mul_add,mul_assoc]
  | zero => simp [diag]
  | add _ _ _ _ i j =>
    rw [diag,map_add,add_add_add_comm]
    exact dvd_add i j
  | smul c _ _ i =>
    rw [diag,map_smul,← smul_add,smul_eq_C_mul]
    exact dvd_mul_of_dvd_right i _

private theorem eta_degree (i : Fin 4) (h : i = 1 ∨ i = 3) :
    degreeOf i (eta : Poly a b) = 1 := by
  have aux (j : Fin 4) (hj : i ≠ j) :
      degreeOf i (X i + X j : Poly a b) = 1 := by
    have lt : degreeOf i (X j : Poly a b) < degreeOf i (X i : Poly a b) := by
      rw [degreeOf_X_of_ne (by grind),degreeOf_X_self]; decide
    rw [degreeOf_add_eq_of_degreeOf_lt lt,degreeOf_X_self]
  unfold eta
  rcases h with rfl|rfl
  · exact aux _ (by decide)
  rw [add_comm]
  exact aux _ (by decide)

theorem divide_lead (G : B1 a b 1) (h : ZeroTests G) (f : Vec0 a b) (hf : f ∈ limB G 0) :
    ∃ P ∈ span a b (fun i j s t => i < a ∧ j < b ∧ s = 0 ∧ t < b), lead0 f = eta * P := by
  have mem := lead_mem f
  have d := diag_dvd _ mem
  rw [diag_zero _ mem (h.diag f hf),add_zero] at d
  obtain ⟨P,e⟩ := d
  refine ⟨P,span_iff.mpr ?_,e⟩
  intro m hm
  have np : P ≠ 0 := by rintro rfl; simp at hm
  have ne : (eta : Poly a b) ≠ 0 := right_ne_zero_of_mul wz_ne
  rw [e] at mem
  obtain ⟨n,hn⟩ := support_nonempty.mpr (mul_ne_zero ne np)
  have ha := (span_iff.mp mem n hn).1
  have bound (i : Fin 4) (k : ℕ)
      (u : ∀ n : Fin 4 →₀ ℕ, leadShape a b (n 0) (n 1) (n 2) (n 3) → n i ≤ k) :
      degreeOf i (eta : Poly a b) + m i ≤ k := by
    have h' : degreeOf i (eta * P) ≤ k :=
      degreeOf_le_iff.mpr fun n hn => u n (span_iff.mp mem n hn)
    rw [degreeOf_mul_eq ne np] at h'
    exact le_trans (Nat.add_le_add_left (degreeOf_le_iff.mp le_rfl m hm) _) h'
  have x' := bound 0 (a-1) (fun _ h => Nat.le_sub_one_of_lt h.1)
  have y' := bound 1 b (fun _ h => h.2.1)
  have s' := bound 2 0 (fun _ h => h.2.2.1.le)
  have t' := bound 3 b (fun _ h => h.2.2.2)
  rw [eta_degree _ (Or.inl rfl)] at y'
  rw [eta_degree _ (Or.inr rfl)] at t'
  omega

#print axioms top_mono
#print axioms divide_lead
end
end Harborth.ThreeOdd47.Slot.Lim
