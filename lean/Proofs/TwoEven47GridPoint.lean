import TwoEven47GridCollapse
import TwoEven47GridRaw
import TwoEven47GridMask
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

abbrev Coeff (a d j : ℕ) := Box a d j → Polynomial (K a d)
abbrev Tab (a d : ℕ) := A d → A a → A d → A a → Polynomial (K a d)

def sh (i : Box a d j) : Path.Powers :=
  ⟨i.2.1.val,i.1.val,d-1-(i.2.2.val-a),min i.2.2.val a⟩

def Normalized (f : Vec a d j) (P : Coeff a d j) :=
  ∀ i, inc (P i) = eps (K a d) ^ min i.2.2.val a * f i

def numerator (P : Coeff a d j) : Tab a d := fun q p t r =>
  ∑ i, P i * Polynomial.C (mono (sh i) q p t r)

def bit (D : B1 a d) (p : A a) (q : A d) (t : T a d) :=
  algebraMap F (K a d) (D.R (.inl (p,q)) (.inr t))

def w (D : B1 a d) (p : A a) (q : A d) (r : A a) (t : A d) :=
  weight s p * weight u q * (weight s r * weight u t) *
    (bit D p q (.inl r)+bit D p q (.inr t))

def rational (D : B1 a d) (R : Tab a d) (L : Slot a d) :=
  ∑ p, ∑ q, ∑ r, ∑ t, emb a d (w D p q r t * L q p t r) *
    inc (R q p t r) * (1 + eps (K a d) * emb a d (s r) * emb a d (u t))⁻¹

lemma sep (x y : K a d) (hy : y ≠ 0) :
    1 + eps (K a d) * emb a d x * emb a d y ≠ 0 := by
  intro e
  have h := (CharTwo.add_eq_zero.mp e).symm
  apply apart_eps hy (x:=x)
  apply mul_right_cancel₀ ((map_ne_zero_iff _ (emb a d).injective).mpr hy)
  rwa [inv_mul_cancel₀ ((map_ne_zero_iff _ (emb a d).injective).mpr hy)]

lemma inc_emb (x : K a d) : inc (Polynomial.C x) = emb a d x := rfl
variable {P : Coeff a d j} {f : Vec a d j} (D : B1 a d)

theorem point (hn : Normalized f P) (e : Path.Powers) (ha : e.y < a) (hd : e.v ≤ d)
    (p : A a) (q : A d) (i : Box a d j) :
    (∏ t : A d, emb a d (u t)) * (∑ r : A a, ∑ t : A d,
      emb a d (w D p q r t * mono e q p t r) *
      inc (P i * Polynomial.C (mono (sh i) q p t r)) *
      (1 + eps (K a d) * emb a d (s r) * emb a d (u t))⁻¹) =
    eps (K a d) ^ (2*a-1) * (eps (K a d))⁻¹ ^ e.y * (∑ r : T a d, emb a d (base D r p q e.s e.u) *
      (weight labA r * labA r ^ (d+e.y-e.v) *
        (f i * emb a d (s p) ^ i.1.val * emb a d (u q) ^ i.2.1.val * labA r ^ i.2.2.val))) := by
  let C : T a d → Ext a d := fun r => emb a d (bit D p q r)
  let G := emb a d (weight s p * weight u q * s p ^ e.s * u q ^ e.u * s p ^ i.1.val * u q ^ i.2.1.val) * f i
  have z := congrArg (G * ·) (Rational.collapse (emb a d ∘ u) (emb a d ∘ s) (eps (K a d)) C
    ((emb a d).injective.comp s_injective) ((emb a d).injective.comp u_injective) (tau_ne _)
    (fun p => (map_ne_zero_iff _ (emb a d).injective).mpr (s_ne p))
    (fun q => (map_ne_zero_iff _ (emb a d).injective).mpr (u_ne q))
    (fun p q => sep _ _ (u_ne q))
    (min i.2.2.val a) (d-1-(i.2.2.val-a)) i.2.2.val e.y e.v
    (by have := q.isLt;omega) (by omega) (by have := q.isLt;omega) ha hd)
  convert z using 1
  · simp only [mul_sum]
    apply sum_congr rfl;intro r _
    apply sum_congr rfl;intro t _
    simp only [w,mono,sh,map_mul,inc_emb,hn i,map_add,map_pow,G,C,weight,
      map_prod,map_inv₀,Function.comp_apply,pow_add]
    ring
  simp only [mul_sum]
  apply sum_congr rfl;intro r _
  change _ = G * (_ * (C r * (weight labA r * labA r ^ _ * labA r ^ _)))
  simp only [G,C,bit,Special.base,map_mul,map_pow]
  ring

#print axioms point
end
end Harborth.TwoEven47.Positive
