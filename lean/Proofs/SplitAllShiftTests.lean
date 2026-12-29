import SplitAllShift
namespace Harborth.EvenStage.Cluster
open Harborth.Paper1 Harborth.SplitAll OrderOne.Shift BundleAll Polynomial Finset
open Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] {m n A p b t : ℕ}
set_option maxHeartbeats 2200000

lemma transfer_sum {T : Type} [Fintype T] (x y w f : T → K) (F : T → K[X])
    (φ : K →+* Fr K) (r : Fr K) (N : ℕ)
    (hx : ∀ i, φ (x i) = OrderOne.Shift.base (x i) + inc X)
    (hy : ∀ i, φ (y i) = OrderOne.Shift.base (y i) + inc X)
    (hw : ∀ i, φ (w i) = OrderOne.Shift.base (w i))
    (hF : ∀ i, inc (F i) = r * φ (f i))
    (h : ∀ u ≤ A, ∀ v ≤ b, ∑ i, w i * f i * x i^u * y i^v = 0) :
    ∑ i, w i * (F i).coeff N * x i^A * y i^b = 0 := by
  let z := fun i => OrderOne.Shift.base (w i) * φ (f i)
  have g := lower_all (T:=T) (p:=A) (q:=b) (r:=0) (s:=0)
    (fun i => OrderOne.Shift.base (x i)) (fun i => OrderOne.Shift.base (y i))
    (fun _ => 0) (fun _ => 0) z (inc X) 0
  have g' : (∑ i, z i * OrderOne.Shift.base (x i)^A * OrderOne.Shift.base (y i)^b) = 0 := by
    simp only [pow_zero,mul_one] at g
    apply g
    intro u hu v hv c hc d hd
    have e := congrArg φ (h u hu v hv)
    simp only [map_sum,map_mul,map_pow,map_zero,hx,hy,hw] at e
    simpa [show c = 0 by omega,show d = 0 by omega,z] using e
  have zero : (∑ i, C (w i * x i^A * y i^b) * F i) = 0 := by
    apply inc_inj
    rw [map_zero,← mul_zero r,← g',mul_sum,map_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [map_mul,hF,map_pow,z,OrderOne.Shift.base,RingHom.coe_comp,Function.comp_apply]
    ring
  have e := congrArg (fun P : K[X] => P.coeff N) zero
  simp only [finsetSum_coeff,coeff_C_mul,coeff_zero] at e
  exact (sum_congr rfl fun _ _ => by ring).trans e

variable [CharP K 2]
theorem transfer_tests {x : Fin n → K} {y : Fin m → K} {T : Fin m → Fin n → Fin n → K}
    {Q P : K → K → K → K} (φ : K →+* Fr K) (r : Fr K) (N : ℕ) (F : K → K → K → K[X])
    (hx : ∀ i, φ (x i) = OrderOne.Shift.base (x i) + inc X)
    (hy : ∀ i, φ (y i) = OrderOne.Shift.base (y i))
    (bit : ∀ z i j, T z i j = 0 ∨ T z i j = 1)
    (hP : ∀ u v w, P u v w = (F u v w).coeff N)
    (hF : ∀ u v w, φ u = OrderOne.Shift.base u + inc X → φ w = OrderOne.Shift.base w + inc X →
      φ v = OrderOne.Shift.base v → inc (F u v w) = r * φ (Q u v w))
    (h : Tests x y A b p T Q) : Tests x y A b p T P := by
  intro k l s hk hl hs
  let wt := fun z i j => lagrangeWeight y z * y z^s * lagrangeWeight x i *
    lagrangeWeight x j * T z i j * (x i + x j)
  have bw (z i j) : φ (T z i j) = OrderOne.Shift.base (T z i j) := by
    rcases bit z i j with e|e <;> simp [e]
  have sh (i j) : φ (x i + x j) = OrderOne.Shift.base (x i + x j) := by
    rw [map_add,hx,hx,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,map_add]
  have hw (z i j) : φ (wt z i j) = OrderOne.Shift.base (wt z i j) := by
    unfold wt
    simp only [map_mul,sh,bw,map_pow,hy,lagrangeWeight,map_prod,map_inv₀,map_sub,hx,
      add_sub_add_right_eq_sub]
  have res := transfer_sum (A:=k) (b:=l) (T:=Fin m × Fin n × Fin n)
    (fun i => x i.2.1) (fun i => x i.2.2) (fun i => wt i.1 i.2.1 i.2.2)
    (fun i => Q (x i.2.1) (y i.1) (x i.2.2)) (fun i => F (x i.2.1) (y i.1) (x i.2.2))
    φ r N (fun i => hx _) (fun i => hx _) (fun i => hw _ _ _)
    (fun i => hF _ _ _ (hx _) (hx _) (hy _))
  simp only [Fintype.sum_prod_type] at res
  simp only [hP,localTest,EvenScalar.Grid.tested,mul_sum]
  refine Eq.trans (sum_congr rfl fun z _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_) (res ?_)
  · unfold wt;ring
  intro u hu v hv
  have eq := h u v s (by omega) (by omega) hs
  simp only [localTest,EvenScalar.Grid.tested,mul_sum] at eq
  refine Eq.trans (sum_congr rfl fun z _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_) eq
  unfold wt;ring

#print axioms transfer_tests
end
end Harborth.EvenStage.Cluster
