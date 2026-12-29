import TwoEven47GridLow
namespace Harborth.TwoEven47.Special
open Even47 Finset Matrix Module LinearMap Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift
open Harborth.ThreeOdd47.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

variable {f : Vec a d j} {v : Small a d j} {D : B1 a d} {e g h : ℕ}

theorem high_eq (hf : f ∈ specA D j) (ha : 0 < a) (he : e < a+j)
    (hg : g+1 < d+j) (hh : h < d) :
    raw D f e (g+1) (a+d-1-h) = raw D f e g (a+d-1-h-1) := by
  obtain ⟨c,eq⟩ := raw_rhs hf
  rw [eq ⟨e,he⟩ ⟨g+1,hg⟩ ⟨a+d-1-h,by omega⟩,
    eq ⟨e,he⟩ ⟨g,by omega⟩ ⟨a+d-1-h-1,by omega⟩]
  apply sum_congr rfl;intro p _
  simp only
  have nz := (map_ne_zero_iff _ (emb a d).injective).mpr (u_ne p)
  rw [pow_succ,show a+d-1-h=a+d-1-h-1+1 by omega,pow_succ _ (a+d-1-h-1),
    Nat.add_sub_cancel]
  field_simp

def eta (a d : ℕ) : Slot a d := fun i _ q _ => u i + u q

theorem atB_eta (D : B1 a d) (P : Slot a d) (e g h : ℕ) :
    atB D (eta a d * P) e g h = atB D P e (g+1) h + atB D P e g (h+1) := by
  simp only [atB,← sum_add_distrib]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  apply sum_congr rfl;intro t _
  simp only [Pi.mul_apply,eta,base,pow_succ]; ring

theorem high_test (hf : f ∈ specA D j) (k : Normal f v) (ha : 0 < a) (he : e < a+j)
    (hg : g+1 < d+j) (hh : h < d) :
    (if h+1=d then atA D (lead v) e g (a-1) else 0) + atB D (eta a d * wide v) e g h = 0 := by
  have r := raw_red (n:=a) (h:=a+d-1-h) D k le_rfl (by omega) (by omega) e (g+1)
  have t := raw_red (n:=a) (h:=a+d-1-h-1) D k le_rfl (by omega) (by omega) e g
  rw [high_eq hf ha he hg hh] at r
  have z := (r.add t).eq_zero (CharTwo.add_self_eq_zero _)
  simp only [Nat.sub_self,pow_zero,mul_one,zero_pow (by omega : a+(a+d-1-h)-(2*a-1) ≠ 0),
    mul_zero,zero_mul,zero_add,show a+d-1-(a+d-1-h) = h by omega,
    show a+d-1-(a+d-1-h-1) = h+1 by omega] at z
  rw [atB_eta]
  apply (mul_eq_zero.mp (show uProd a d * _ = 0 from ?_)).resolve_left uProd_ne
  by_cases eq : h+1=d
  · rw [if_pos eq]
    rw [show a+d-1-h-1=a-1 by omega,show a+(a-1)-(2*a-1)=0 by omega,pow_zero,mul_one] at z
    rw [← z];ring
  rw [if_neg eq]
  rw [zero_pow (by omega : a+(a+d-1-h-1)-(2*a-1) ≠ 0),mul_zero,zero_mul,zero_add] at z
  simpa only [mul_add,zero_add] using z

#print axioms high_test
end
end Harborth.TwoEven47.Special
