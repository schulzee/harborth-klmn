import ThreeOdd47LiftFrac
import ThreeOdd47TransferSpan
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Even47 (F weight)
open Harborth.EvenStage.OrderOne.Shift Harborth.SplitAll Harborth.Even47.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

abbrev Coeff (a b l m : ℕ) := Index a b l m → Polynomial (K a b)
def S (a k : ℕ) := min k a
def Tm (a b k : ℕ) := b-(k-a)
def tau (a b : ℕ) := eps (K a b)
def Normalized (n : ℕ) (f : Vect a b l m) (P : Coeff a b l m) :=
  ∀ i, inc (P i) = tau a b ^ S n i.2.2.val * f i

def gridA (P : Coeff a b l m) (p q : Grid a b) :=
  ∑ i, P i * Polynomial.C (atPair p q (mono i.1.val i.2.1.val
    (S a i.2.2.val) (Tm a b i.2.2.val)))

def rational (G : B1 a b 1) (R : Grid a b → Grid a b → Polynomial (K a b))
    (D : Poly a b) :=
  ∑ p, ∑ q, emb a b (wt p * wt q * spoke G p q * atPair p q D) *
    inc (R p q) * (1 + tau a b * emb a b (x q.1) * emb a b (y q.2))⁻¹

lemma sep (x y : K a b) (hy : y ≠ 0) :
    1 + tau a b * emb a b x * emb a b y ≠ 0 := by
  intro e
  have h := (CharTwo.add_eq_zero.mp e).symm
  apply apart_eps hy (x:=x)
  change tau a b * emb a b x = (emb a b y)⁻¹
  apply mul_right_cancel₀ ((map_ne_zero_iff _ (emb a b).injective).mpr hy)
  rwa [inv_mul_cancel₀ ((map_ne_zero_iff _ (emb a b).injective).mpr hy)]

lemma inc_emb (x : K a b) : inc (Polynomial.C x) = emb a b x := rfl

variable {P : Coeff a b l m} {f : Vect a b l m} (G : B1 a b 1)

lemma spoke_mask (p q : Grid a b) : spoke G p q =
    mask G 0 p.1 p.2 (.inl q.1) + mask G 0 p.1 p.2 (.inr q.2) := rfl

lemma pointA (hn : Normalized a f P) (e g h d : ℕ) (ha : h ≤ a) (db : d ≤ b)
    (p : O a) (q : O b) (i : Index a b l m) :
    (∏ t : O b, emb a b (y t)) * (∑ s : O a, ∑ t : O b,
      emb a b (wt (p,q) * wt (s,t) * spoke G (p,q) (s,t) *
        atPair (p,q) (s,t) (mono e g h d)) *
      inc (P i * Polynomial.C (atPair (p,q) (s,t) (mono i.1.val i.2.1.val
        (S a i.2.2.val) (Tm a b i.2.2.val)))) *
      (1 + tau a b * emb a b (x s) * emb a b (y t))⁻¹) =
    tau a b ^ (2*a) * (tau a b)⁻¹ ^ h * (∑ r : T a b, emb a b (base G r p q e g) *
      (weight labA r * labA r ^ (b+h-d) *
        (f i * emb a b (x p) ^ i.1.val * emb a b (y q) ^ i.2.1.val * labA r ^ i.2.2.val))) := by
  let C : T a b → Ext a b := fun r => emb a b (mask G 0 p q r)
  let A := emb a b (wt (p,q) * x p ^ e * y q ^ g * x p ^ i.1.val * y q ^ i.2.1.val) * f i
  have z := congrArg (A * ·) (collapse (emb a b ∘ y) (emb a b ∘ x) (tau a b) C
    ((emb a b).injective.comp xin) ((emb a b).injective.comp yin) (tau_ne _)
    (fun p => (map_ne_zero_iff _ (emb a b).injective).mpr (x_ne p))
    (fun q => (map_ne_zero_iff _ (emb a b).injective).mpr (y_ne q))
    (fun p q => sep _ _ (y_ne q))
    (S a i.2.2.val) (Tm a b i.2.2.val) i.2.2.val h d
    (by unfold S Tm;omega) (by unfold S;omega) (by unfold Tm;omega) ha db)
  convert z using 1
  · simp only [mul_sum]
    apply sum_congr rfl;intro s _
    apply sum_congr rfl;intro t _
    simp only [spoke_mask,at_mono,map_mul,inc_emb,hn i,map_add,map_pow,A,wt,C,weight,
      map_prod,map_inv₀,Function.comp_apply,pow_add]
    ring
  simp only [mul_sum]
  apply sum_congr rfl;intro r _
  change _ = A * (_ * (C r * (weight labA r * labA r ^ _ * labA r ^ _)))
  simp only [A,C,wt,base,map_mul,map_pow]
  ring
#print axioms pointA
lemma rationalA (hn : Normalized a f P) (e g h d : ℕ) (ha : h ≤ a) (db : d ≤ b) :
    (∏ t : O b, emb a b (y t)) * rational G (gridA P) (mono e g h d) =
    tau a b ^ (2*a) * (tau a b)⁻¹ ^ h * raw G labA f e g (b+h-d) := by
  simp only [rational,raw,gridA,value,Fintype.sum_prod_type (α₁:=O a) (α₂:=O b),map_sum,mul_sum,sum_mul]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  simp_rw [sum_comm (s:=univ) (t:=(univ : Finset (Index a b l m)))]
  apply sum_congr rfl;intro i _
  simpa only [mul_sum] using pointA G hn e g h d ha db p q i
#print axioms rationalA
