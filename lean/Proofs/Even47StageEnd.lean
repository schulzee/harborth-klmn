import Even47StageTerminal
import Even47KeysStep
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

variable {U : ℕ → Slot a d}

theorem final_free (h : J ∈ spanOf (cut a d (level a d))) {e : Powers} (he : e.u < d)
    (p r : A a) (q : A d) : ∑ b, weight (u (a:=a)) b * (J * mono e : Slot a d) b p q r = 0 := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨f,hf,rfl⟩ := h
    let c := s (d:=d) p ^ f.s * u q ^ f.v * s r ^ f.y * s p ^ e.s * u q ^ e.v * s r ^ e.y
    rw [← mul_zero c,← free (u_injective (a:=a) (d:=d)) (m:=f.u+e.u)
      (by unfold cut level at hf; omega),mul_sum]
    apply sum_congr rfl; intro b _
    simp only [mono,Pi.mul_apply,pow_add,c]; ring
  | zero => simp
  | add x y _ _ hx hy => simp only [add_mul,Pi.add_apply,mul_add,sum_add_distrib,hx,hy,zero_add]
  | smul c x _ hx =>
    rw [← mul_zero c,← hx,mul_sum,smul_mul_assoc]
    apply sum_congr rfl; intro b _
    simp [mul_left_comm]

theorem final_tests (h : J ∈ spanOf (cut a d (level a d))) {B : Sequence a d}
    (resp : Positive D J B (level a d)) :
    ∀ p < d, ∀ q < d, ∀ n < 2*a, Compare.Z D s u B n (level a d) p q = 0 := by
  intro p hp q hq n hn
  let e := n/2
  let l := n-e
  have he : e < a := by unfold e; omega
  have hl : l ≤ a := by unfold l e; omega
  rw [show n=e+l by unfold l e; omega,resp _ _ _ _ hp.le hq he hl]
  simp only [HH,Limits.horizontal,mul_add,Pi.add_apply,sum_add_distrib,
    final_free h (e:=⟨p,e,q,l⟩) hp,final_free h (e:=⟨q,e,p,l⟩) hq,zero_add,mul_zero,sum_const_zero]

theorem end_stage (aa : 2 ≤ a) (dd : 2 ≤ d) (tower : Tower J U)
    (h : U (level a d) ∈ spanOf (cut a d (level a d))) (alt : AltRows J)
    (prior : Prior D J U (level a d+1)) : ∀ b p t, J b p t p = 0 := by
  have hu : AlgebraicIndependent F (u (a:=a) (d:=d)) :=
    (independent_nodes a d).comp (fun q => .inl (.inr q)) (by intro p q e; simpa using e)
  have al := divisions (by omega) tower alt prior
  have prev : Prior D J U (level a d) :=
    ⟨prior.1,fun m hm ml => prior.2 m hm (by omega)⟩
  have z := Compare.end_rows D dd s_injective hu (slices U) (level a d)
    (last_box h (al _ (by omega : level a d ≤ level a d+1)).1)
    (fun m hm => (al m (by omega)).2)
    (quotients_of_prior (by omega) tower alt prev)
    (final_tests h (prior.2 _ (by unfold level;omega) (by omega)))
  intro b p t
  rw [← tower.start]
  exact z 0 (Nat.zero_le _) p b t

#print axioms end_stage
end
end Harborth.Even47.Ordered
