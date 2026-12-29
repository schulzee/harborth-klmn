import ThreeOdd47LiftGrid
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Even47 (F weight)
open Harborth.EvenStage.OrderOne.Shift Harborth.SplitAll Harborth.Even47.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

def gridB (P : Coeff a b l m) (p q : Grid a b) :=
  ∑ i, P i * Polynomial.C (atPair p q (mono i.1.val i.2.1.val
    (Tm b a i.2.2.val) (S b i.2.2.val)))


variable {P : Coeff a b l m} {f : Vect a b l m} (G : B1 a b 1)
lemma pointB (hn : Normalized b f P) (e g h d : ℕ) (ha : h ≤ a) (db : d ≤ b)
    (p : O a) (q : O b) (i : Index a b l m) :
    (∏ s : O a, emb a b (x s)) * (∑ s : O a, ∑ t : O b,
      emb a b (wt (p,q) * wt (s,t) * spoke G (p,q) (s,t) *
        atPair (p,q) (s,t) (mono e g h d)) *
      inc (P i * Polynomial.C (atPair (p,q) (s,t) (mono i.1.val i.2.1.val
        (Tm b a i.2.2.val) (S b i.2.2.val)))) *
      (1 + tau a b * emb a b (x s) * emb a b (y t))⁻¹) =
    tau a b ^ (2*b) * (tau a b)⁻¹ ^ d * (∑ r : T a b, emb a b (base G r p q e g) *
      (weight labB r * labB r ^ (a+d-h) *
        (f i * emb a b (x p) ^ i.1.val * emb a b (y q) ^ i.2.1.val * labB r ^ i.2.2.val))) := by
  let C : T b a → Ext a b := fun r => emb a b (mask G 0 p q r.swap)
  let A := emb a b (wt (p,q) * x p ^ e * y q ^ g * x p ^ i.1.val * y q ^ i.2.1.val) * f i
  have z := congrArg (A * ·) (collapse (emb a b ∘ x) (emb a b ∘ y) (tau a b) C
    ((emb a b).injective.comp yin) ((emb a b).injective.comp xin) (tau_ne _)
    (fun p => (map_ne_zero_iff _ (emb a b).injective).mpr (y_ne p))
    (fun q => (map_ne_zero_iff _ (emb a b).injective).mpr (x_ne q))
    (fun p q => sep _ _ (x_ne q))
    (S b i.2.2.val) (Tm b a i.2.2.val) i.2.2.val d h
    (by unfold S Tm;omega) (by unfold S;omega) (by unfold Tm;omega) db ha)
  convert z using 1
  · rw [sum_comm]
    simp only [mul_sum]
    apply sum_congr rfl;intro s _
    apply sum_congr rfl;intro t _
    simp only [spoke_mask,at_mono,map_mul,inc_emb,hn i,map_add,map_pow,A,wt,C,weight,
      map_prod,map_inv₀,Function.comp_apply,pow_add,Sum.elim_inl,Sum.elim_inr,Sum.swap,mul_right_comm (tau a b) (emb a b (y s))]
    ring
  rw [← (Equiv.sumComm (O b) (O a)).sum_comp]
  simp only [mul_sum,Equiv.sumComm_apply,weight_swap]
  apply sum_congr rfl;intro r _
  have eq : labB (a:=a) (b:=b) r.swap = special (emb a b ∘ y) (emb a b ∘ x) (tau a b) r := by cases r <;> rfl
  rw [eq]
  unfold tau
  simp only [A,C,wt,base,map_mul,map_pow]
  ring
#print axioms pointB
lemma rationalB (hn : Normalized b f P) (e g h d : ℕ) (ha : h ≤ a) (db : d ≤ b) :
    (∏ s : O a, emb a b (x s)) * rational G (gridB P) (mono e g h d) =
    tau a b ^ (2*b) * (tau a b)⁻¹ ^ d * raw G labB f e g (a+d-h) := by
  simp only [rational,raw,gridB,value,Fintype.sum_prod_type (α₁:=O a) (α₂:=O b),map_sum,mul_sum,sum_mul]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  simp_rw [sum_comm (s:=univ) (t:=(univ : Finset (Index a b l m)))]
  apply sum_congr rfl;intro i _
  simpa only [mul_sum] using pointB G hn e g h d ha db p q i
#print axioms rationalB
