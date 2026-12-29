import TwoOdd47LiftDual
namespace Harborth.TwoOdd47
open Harborth.ThreeOdd47 Harborth.ThreeOdd47.Slot
open Harborth.ThreeOdd47.Slot.Lim (diagA diagB topA topB inside S Tm labA labB
  evalA evalB moment reduced Normalized Vect Coeff raw emb tau Ext Index value)
open Finset Matrix Module LinearMap
open Harborth.Even47 (F weight)
open Harborth.EvenStage.OrderOne.Shift Harborth.SplitAll Harborth.Even47.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

open Harborth.ThreeOdd47.Slot.Lim (High interpolate y_ne x_ne gridA gridB rational rationalA rationalB
  GridPoly cutoff_red init tau_ne coeffA coeffB H_A H_B)

lemma rational_red (G : B1 a b 1) (R : GridPoly a b) (D : Poly a b) :
    Red (rational G R D) (init G R D) := by
  apply Red.sum; intro p _
  apply Red.sum; intro q _
  simpa only [Polynomial.coeff_zero_eq_eval_zero,mul_one,Lim.tau] using
    (((Red.const (wt p * wt q * spoke G p q * atPair p q D)).mul (Red.poly (R p q))).mul
      (cutoff_red (x q.1) (y q.2)))

lemma primary {I : Type} [Fintype I] {n h : ℕ} (hh : h < n)
    (G : B1 a b 1) (R : GridPoly a b) (D H : Poly a b) (P : I → Poly a b)
    (v : ∀ p q, (R p q).coeff 0 = atPair p q H)
    (Y : Ext a b) (hy : Y ≠ 0) (r : Ext a b) (s : I → Ext a b) (c : I → K a b)
    (e : r = ∑ i, emb a b (c i) * s i)
    (d : Y * rational G R D = Lim.tau a b ^ (2*n) * (Lim.tau a b)⁻¹ ^ h * r)
    (p : ∀ i, Y * rational G R (P i) = Lim.tau a b ^ (2*n) * (Lim.tau a b)⁻¹ ^ n * s i) :
    M G (H * D) = 0 := by
  have red : Red (rational G R D) 0 := by
    have eq : rational G R D = Lim.tau a b ^ (n-h) * ∑ i, emb a b (c i) * rational G R (P i) := by
      apply mul_left_cancel₀ hy
      rw [d,e]
      have tp : (Lim.tau a b)⁻¹ ^ h = Lim.tau a b ^ (n-h) * (Lim.tau a b)⁻¹ ^ n := by
        have nz : Lim.tau a b ≠ 0 := tau_ne _
        nth_rw 2 [show n=n-h+h by omega]
        rw [pow_add,← mul_assoc,inv_pow (Lim.tau a b) (n-h),mul_inv_cancel₀ (pow_ne_zero _ nz),one_mul]
      rw [tp]
      simp only [mul_sum]
      apply sum_congr rfl;intro i _
      linear_combination -Lim.tau a b ^ (n-h) * emb a b (c i) * p i
    rw [eq]
    have z : Red (∑ i, emb a b (c i) * rational G R (P i))
        (∑ i, c i * init G R (P i)) :=
      Red.sum fun i _ => (Red.const (c i)).mul (rational_red G R (P i))
    simpa [zero_pow (by omega : n-h ≠ 0),Lim.tau] using (eps_red.pow (n-h)).mul z
  have z := ((rational_red G R D).add red).eq_zero (CharTwo.add_self_eq_zero _)
  rw [add_zero] at z
  rw [M,fold_apply,← z]
  apply sum_congr rfl; intro p _
  apply sum_congr rfl; intro q _
  rw [v]
  simp [atPair];ring
#print axioms primary

variable {P : Coeff a b (a+1-j) (b+1-j)} {f : Vect a b (a+1-j) (b+1-j)}
  {G : B1 a b 1} {e g h : ℕ}

lemma primaryA (hn : Normalized a f P) (hf : f ∈ spaceA G j) (hj : 1 ≤ j) (ja : j ≤ a)
    (he : e < a+j) (hg : g < b+j) (hh : h < a) :
    M G (H_A P 0 * mono e g h b) = 0 := by
  obtain ⟨d,eq⟩ := mulA hf ja
  obtain ⟨c,hc⟩ := interpolate (yin (a:=a) (h:=b)) y_ne a
    (fun q => y q ^ g * (y q)⁻¹ ^ h)
  refine primary hh G (gridA P) _ _ (fun i : High b => mono e i.1.val a (b-i.2.val))
    (coeffA P 0) (∏ t : O b, emb a b (y t))
    (prod_ne_zero_iff.mpr fun t _ => (map_ne_zero_iff _ (emb a b).injective).mpr (y_ne t))
    (raw G labA f e g h) (fun i => raw G labA f e i.1.val (a+i.2.val)) c ?_ ?_ ?_
  · have eq' (i : High b) := eq ⟨e,he⟩ ⟨i.1.val,by omega⟩ ⟨a+i.2.val,by omega⟩
    simp only at eq'
    rw [eq ⟨e,he⟩ ⟨g,hg⟩ ⟨h,by omega⟩]
    simp only [eq',mul_sum]
    rw [sum_comm (γ:=High b)]
    apply sum_congr rfl;intro q _
    have z := congrArg (emb a b) (hc q)
    simp only [map_mul,map_pow,map_inv₀,map_sum] at z
    simp only [z,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro p _
    ring
  · simpa only [show b+h-b=h by omega] using rationalA G hn e g h b hh.le le_rfl
  intro i
  simpa only [show b+a-(b-i.2.val)=a+i.2.val by omega] using
    rationalA G hn e i.1.val a (b-i.2.val) le_rfl (by omega)
#print axioms primaryA
lemma primaryB (hn : Normalized b f P) (hf : f ∈ spaceB G j) (hj : 1 ≤ j) (jb : j ≤ b)
    (he : e < a+j) (hg : g < b+j) (hh : h < b) :
    M G (H_B P 0 * mono e g a h) = 0 := by
  obtain ⟨d,eq⟩ := mulB hf jb
  obtain ⟨c,hc⟩ := interpolate (xin (a:=a) (h:=b)) x_ne b
    (fun q => x q ^ e * (x q)⁻¹ ^ h)
  refine primary hh G (gridB P) _ _ (fun i : High a => mono i.1.val g (a-i.2.val) b)
    (coeffB P 0) (∏ t : O a, emb a b (x t))
    (prod_ne_zero_iff.mpr fun t _ => (map_ne_zero_iff _ (emb a b).injective).mpr (x_ne t))
    (raw G labB f e g h) (fun i => raw G labB f i.1.val g (b+i.2.val)) c ?_ ?_ ?_
  · have eq' (i : High a) := eq ⟨i.1.val,by omega⟩ ⟨g,hg⟩ ⟨b+i.2.val,by omega⟩
    simp only at eq'
    rw [eq ⟨e,he⟩ ⟨g,hg⟩ ⟨h,by omega⟩]
    simp only [eq',mul_sum]
    rw [sum_comm (γ:=High a)]
    apply sum_congr rfl;intro q _
    have z := congrArg (emb a b) (hc q)
    simp only [map_mul,map_pow,map_inv₀,map_sum] at z
    simp only [z,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro p _
    ring
  · simpa only [show a+h-a=h by omega] using rationalB G hn e g a h le_rfl hh.le
  intro i
  simpa only [show a+b-(a-i.2.val)=b+i.2.val by omega] using
    rationalB G hn i.1.val g (a-i.2.val) b (by omega) le_rfl
#print axioms primaryB
