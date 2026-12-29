import Even47StageEnd
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i m c p q e g h : ℕ} {D : B1 a d} {J Q : Slot a d}
set_option maxHeartbeats 1300000

def VM (D : B1 a d) (p e g h : ℕ) : Slot a d →ₗ[K a d] K a d where
  toFun J := Limits.vertical D fun k b t => ∑ r, weight s r *
    ((u k+u b)*J k r b t*u k ^ p*s r ^ e*u b ^ g*s t ^ h)
  map_add' := by intros; simp only [Limits.vertical,Pi.add_apply,mul_add,add_mul,sum_add_distrib]
  map_smul' := by
    intros
    simp only [Limits.vertical,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem vm_short (D : B1 a d) (hJ : J ∈ spanOf (fun z => z.s+e+2 ≤ 2*a)) (p g h : ℕ) :
    VM D p e g h J = 0 := by
  induction hJ using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨z,hz,rfl⟩ := hz
    have eq (k b : A d) (t : A a) : ∑ r, weight s r *
        ((u k+u b)*(mono z : Slot a d) k r b t*u k ^ p*s r ^ e*u b ^ g*s t ^ h) = 0 := by
      rw [← mul_zero ((u k+u b)*u k ^ z.u*u b ^ z.v*s t ^ z.y*u k ^ p*u b ^ g*s t ^ h : K a d),
        ← free (s_injective (a:=a) (d:=d)) (m:=z.s+e) hz,mul_sum]
      apply sum_congr rfl; intro r _
      simp only [mono,pow_add]; ring
    simp only [VM,LinearMap.coe_mk,AddHom.coe_mk,Limits.vertical,eq,mul_zero,sum_const_zero]
  | zero => simp
  | add X Y _ _ hX hY => rw [map_add,hX,hY,zero_add]
  | smul x X _ hX => rw [map_smul,hX,smul_zero]

theorem vm_W {ha : 0 < a} (hJ : J ∈ W D ha) (hp : p < d) (he : e < a)
    (hg : g+e < a+d) (hh : h+e < 2*a) : VM D p e g h J = 0 := by
  induction hJ using Submodule.span_induction with
  | mem _ hz =>
    change Atom D ha _ at hz
    cases hz with
    | box z => apply vm_short; apply base_in; simp only; omega
    | colL _ f => apply vm_short; apply highC_in; intros; simp only; omega
    | colR _ f =>
      apply vm_short; apply rev_span; apply highC_in; intros; simp only [Powers.flip]; omega
    | rowR _ f =>
      apply vm_short; apply rev_span; apply highR_in; intros; simp only [Powers.flip]; omega
    | rowL x f =>
      by_cases short : e+x.val < a
      · apply vm_short; apply highR_in; intros; simp only; omega
      have z := row_test ha f ⟨p,hp⟩ ⟨g,by omega⟩ ⟨h,by omega⟩
      rw [← mul_zero (∑ r, weight (s (a:=a) (d:=d)) r * s (a:=a) (d:=d) r ^ (a-1+x.val+e)),← z]
      simp only [VM,LinearMap.coe_mk,AddHom.coe_mk,Limits.vertical,mul_sum,row_grid ha,highR]
      simp only [sum_mul,pow_add]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  | zero => simp
  | add X Y _ _ hX hY => rw [map_add,hX,hY,zero_add]
  | smul x X _ hX => rw [map_smul,hX,smul_zero]

#print axioms vm_W
end
end Harborth.Even47.Ordered
