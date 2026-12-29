import TwoEven47GridInterp
namespace Harborth.TwoEven47.Special
open Even47 Finset Matrix Module LinearMap Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift
open Harborth.ThreeOdd47.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

variable {f : Vec a d j} {v : Small a d j} {D : B1 a d} {e g h : ℕ}

theorem low_eq (hf : f ∈ specA D j) (hd : 0 < d)
    (he : e < a+j) (hg : g < d+j) (hh : h < a-1) :
    ∃ c : High d → K a d, raw D f e g h =
      ∑ i, emb a d (c i) * raw D f e i.1.val (a-1+i.2.val) := by
  obtain ⟨w,eq⟩ := raw_rhs hf
  obtain ⟨c,hc⟩ := interpolate (u_injective (a:=a) (d:=d)) u_ne hd (a-1)
    (fun p => u p ^ g * (u p)⁻¹ ^ h)
  refine ⟨c,?_⟩
  have eq' (i : High d) := eq ⟨e,he⟩ ⟨i.1.val,by omega⟩ ⟨a-1+i.2.val,by omega⟩
  simp only at eq'
  rw [eq ⟨e,he⟩ ⟨g,hg⟩ ⟨h,by omega⟩]
  simp only [eq',mul_sum]
  rw [sum_comm (γ:=High d)]
  apply sum_congr rfl; intro p _
  have z := congrArg (emb a d) (hc p)
  simp only [map_mul,map_pow,map_inv₀,map_sum] at z
  rw [z,sum_mul]
  apply sum_congr rfl;intro i _
  ring

theorem low_test (hf : f ∈ specA D j) (k : Normal f v) (hd : 0 < d)
    (he : e < a+j) (hg : g < d+j) (hh : h < a-1) : atA D (lead v) e g h = 0 := by
  obtain ⟨c,eq⟩ := low_eq hf hd he hg hh
  let n := 2*a-1-h
  have na : a < n := by unfold n; omega
  have top (i : High d) : Red
      (eps (K a d)^n * raw D f e i.1.val (a-1+i.2.val)) 0 := by
    have z := raw_red (n:=n) (h:=a-1+i.2.val) D k (by omega) (by omega) (by omega) e i.1.val
    simpa [zero_pow (by omega : n-a ≠ 0),
      zero_pow (by omega : n+(a-1+i.2.val)-(2*a-1) ≠ 0)] using z
  have z := raw_red (n:=n) (h:=h) D k (by omega) (by unfold n;omega) (by omega) e g
  have t : Red (eps (K a d)^n * raw D f e g h) 0 := by
    rw [eq,mul_sum]
    have r : Red (∑ i, eps (K a d)^n * (emb a d (c i) * raw D f e i.1.val (a-1+i.2.val)))
        (∑ _ : High d, (0 : K a d)) := by
      apply Red.sum;intro i _
      rw [mul_left_comm]
      simpa using (Red.const (c i)).mul (top i)
    simpa using r
  have hz := (z.add t).eq_zero (CharTwo.add_self_eq_zero _)
  simpa [zero_pow (by omega : n-a ≠ 0),show n+h-(2*a-1)=0 by unfold n;omega,uProd_ne] using hz

#print axioms low_test
end
end Harborth.TwoEven47.Special
