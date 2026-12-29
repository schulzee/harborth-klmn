import Even47KeysBand
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i m c p q e g h : ℕ} {D : B1 a d} {J Q : Slot a d}
set_option maxHeartbeats 1300000

def CM (D : B1 a d) (p e g h : ℕ) : Slot a d →ₗ[K a d] K a d where
  toFun J := Limits.horizontal D fun r b t => ∑ k, weight u k *
    ((s r+s t)*J k r b t*u k ^ p*s r ^ e*u b ^ g*s t ^ h)
  map_add' := by intros; simp only [Limits.horizontal,Pi.add_apply,mul_add,add_mul,sum_add_distrib]
  map_smul' := by
    intros
    simp only [Limits.horizontal,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem cm_short (D : B1 a d) (hJ : J ∈ spanOf (fun z => z.u+p+2 ≤ 2*d)) (e g h : ℕ) :
    CM D p e g h J = 0 := by
  induction hJ using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨z,hz,rfl⟩ := hz
    have eq (r : A a) (b : A d) (t : A a) : ∑ k, weight u k *
        ((s r+s t)*(mono z : Slot a d) k r b t*u k ^ p*s r ^ e*u b ^ g*s t ^ h) = 0 := by
      rw [← mul_zero ((s r+s t)*s r ^ z.s*u b ^ z.v*s t ^ z.y*s r ^ e*u b ^ g*s t ^ h : K a d),
        ← free (u_injective (a:=a) (d:=d)) (m:=z.u+p) hz,mul_sum]
      apply sum_congr rfl; intro k _
      simp only [mono,pow_add]; ring
    simp only [CM,LinearMap.coe_mk,AddHom.coe_mk,Limits.horizontal,eq,mul_zero,sum_const_zero]
  | zero => simp
  | add X Y _ _ hX hY => rw [map_add,hX,hY,zero_add]
  | smul x X _ hX => rw [map_smul,hX,smul_zero]

theorem cm_W {ha : 0 < a} (hJ : J ∈ W D ha) (hp : p < d) (he : e < a)
    (hg : g+p < 2*d) (hh : h+p < a+d) : CM D p e g h J = 0 := by
  induction hJ using Submodule.span_induction with
  | mem _ hz =>
    change Atom D ha _ at hz
    cases hz with
    | box z => apply cm_short; apply base_in; simp only; omega
    | rowL _ f => apply cm_short; apply highR_in; intros; simp only; omega
    | colR _ f =>
      apply cm_short; apply rev_span; apply highC_in; intros; simp only [Powers.flip]; omega
    | rowR _ f =>
      apply cm_short; apply rev_span; apply highR_in; intros; simp only [Powers.flip]; omega
    | colL x f =>
      by_cases short : p+x.val < d
      · apply cm_short; apply highC_in; intros; simp only; omega
      have z := col_test ha f ⟨e,he⟩ ⟨g,by omega⟩ ⟨h,by omega⟩
      rw [← mul_zero (∑ k, weight (u (a:=a) (d:=d)) k * u (a:=a) (d:=d) k ^ (d-1+x.val+p)),← z]
      simp only [CM,LinearMap.coe_mk,AddHom.coe_mk,Limits.horizontal,mul_sum,col_grid ha,highC]
      simp only [sum_mul,pow_add]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  | zero => simp
  | add X Y _ _ hX hY => rw [map_add,hX,hY,zero_add]
  | smul x X _ hX => rw [map_smul,hX,smul_zero]

theorem horizontal_zero {ha : 0 < a} (hJ : J ∈ W D ha) : HorizontalTests D (wSlot a d * J) := by
  intro p e g h hp he hg hh
  refine Eq.trans ?_ (cm_W hJ hp he hg hh)
  simp only [hmon,HH,CM,LinearMap.coe_mk,AddHom.coe_mk]
  apply congrArg; funext r b t
  apply sum_congr rfl; intro k _
  simp only [Pi.mul_apply,wSlot,mono];ring

#print axioms horizontal_zero
end
end Harborth.Even47.Ordered
