import EightSwitchCorrected
import EightGauge
import EightDefs
namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Harborth.EvenScalar Finset
noncomputable section
variable {K : Type} [Field K] {m : ℕ}
set_option maxHeartbeats 1000000

def GaugeAt (D : Data K (2*m+1) 8) (r : Fin (2*m+1)) (T : Finset (Fin 8)) (P : Poly K m) :=
  ∃ (d : Fin 8 → Fin 8 → K) (c : Fin 8 → Fin (2*m+1) → K) (b : Fin (2*m+1) → Fin 8 → K),
    ∀ i j a, j ∉ T → value P (D.u i) (D.x a) ≠ 0 →
      D.matrix r i a j = d i j + c i a + b a j

lemma gaugeBoxSum {ι : Type} [Fintype ι] {p q l : ℕ} {F : ι → K → K → K → K}
    (h : ∀ i, Box p q l (F i)) : Box p q l (fun u v y => ∑ i, F i u v y) := by
  classical
  generalize (univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact ⟨fun _ _ => Deg.konst _,fun _ _ => Deg.konst _,fun _ _ => Deg.konst _⟩
  | @insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

lemma value_box (P : Poly K m) : Box 1 0 (m-3) (fun u _ y => value P u y) := by
  unfold value
  apply gaugeBoxSum
  intro i
  apply gaugeBoxSum
  intro j
  simpa only [pow_zero,mul_one,mul_assoc] using
    (Box.konst (P i j)).mul (Box.powers i.val 0 j.val)
      (g:=1) (h:=0) (i:=m-3) (by omega) (by omega) (by omega)

lemma H_box (P : Poly K m) : Box 3 0 (m-3) (fun u _ y => u^2 * value P u y) := by
  simpa only [pow_zero,mul_one] using (Box.powers 2 0 0).mul (value_box P)
    (g:=3) (h:=0) (i:=m-3) (by omega) (by omega) (by omega)

variable {D : Data K (2*m+1) 8} {r : Fin (2*m+1)} {T : Finset (Fin 8)} {P : Poly K m}

lemma replace_gauge (hm : 3 ≤ m) (d : Fin 8 → Fin 8 → K) (c : Fin 8 → Fin (2*m+1) → K)
    (b : Fin (2*m+1) → Fin 8 → K) {F : K → K → K → K} (hf : Box 6 6 (2*m-1) F) :
    VV D r F = pathSum D (fun i j a => D.matrix r i a j - (d i j + c i a + b a j)) F := by
  have hd : pathSum D (fun i j a => d i j) F = 0 := by
    unfold pathSum
    refine sum_eq_zero fun i _ => ?_
    refine sum_eq_zero fun j _ => ?_
    have h := Deg.sum D.hx (by omega) ((hf.last (D.u i) (D.u j)).mono (by omega))
    rw [← mul_zero (lagrangeWeight D.u i * lagrangeWeight D.u j * d i j),← h,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hc : pathSum D (fun i j a => c i a) F = 0 := by
    unfold pathSum
    refine sum_eq_zero fun i _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun a _ => ?_
    have h := Deg.sum D.hu (by decide) (hf.middle (D.u i) (D.x a))
    rw [← mul_zero (lagrangeWeight D.u i * lagrangeWeight D.x a * c i a),← h,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hb : pathSum D (fun i j a => b a j) F = 0 := by
    unfold pathSum
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun a _ => ?_
    have h := Deg.sum D.hu (by decide) (hf.first (D.u j) (D.x a))
    rw [← mul_zero (lagrangeWeight D.u j * lagrangeWeight D.x a * b a j),← h,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  unfold pathSum at *
  simp only [VV_apply,mul_sub,sub_mul,mul_add,add_mul,sum_sub_distrib,sum_add_distrib,
    hd,hc,hb,add_zero,sub_zero]

lemma Corrected.gaugeAt [CharP K 2] (h : Corrected D r P) :
    ∃ T : Finset (Fin 8), T.card ≤ 5 ∧ GaugeAt D r T P := by
  obtain ⟨T,ht,d,c,b,e⟩ := h
  refine ⟨T,ht,fun i j => valBit K (d i j),fun i a => valBit K (c i a),
    fun a j => valBit K (b a j),?_⟩
  intro i j a hj ne
  rw [Data.matrix,e a i j hj ne]
  dsimp only
  cases d i j <;> cases c i a <;> cases b a j <;> simp [valBit,CharTwo.add_self_eq_zero]

theorem gauge_weight (hm : 3 ≤ m) (g : GaugeAt D r T P) (A : Polynomial K)
    (ha : A.natDegree ≤ 5) (hz : ∀ j ∈ T, A.eval (D.u j) = 0)
    (B : K → K → K → K) (hb : Box 4 1 (m-2) B) (σ : K) :
    VV D r (fun u v y => A.eval v * value P u y * (B u v y + σ * (u^2 * value P u y))) = 0 := by
  obtain ⟨d,c,b,e⟩ := g
  have a : Box 0 5 0 (fun _ v _ => A.eval v) :=
    ⟨fun _ _ => Deg.konst _,fun _ _ => ⟨A,ha,fun _ => rfl⟩,fun _ _ => Deg.konst _⟩
  have h := (a.mul (value_box P) (g:=1) (h:=5) (i:=m-3) (by omega) (by omega) (by omega)).mul
    (hb.add ((Box.konst σ).mul (H_box P) (by omega) (by omega) (by omega)))
    (g:=6) (h:=6) (i:=2*m-1) (by omega) (by omega) (by omega)
  rw [replace_gauge hm d c b h]
  unfold pathSum
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun a _ => ?_
  by_cases hj : j ∈ T
  · simp [hz j hj]
  by_cases hv : value P (D.u i) (D.x a) = 0
  · simp [hv]
  simp [e i j a hj hv]

#print axioms gauge_weight
#print axioms Corrected.gaugeAt
end
end Harborth.EvenStage.Eight

