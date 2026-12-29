import ThreeOdd47LiftZero
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Even47 (F weight)
open Harborth.EvenStage.OrderOne.Shift Harborth.SplitAll Harborth.Even47.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

abbrev Index (a b l m : ℕ) := Box l m (a+b+1)
abbrev Vect (a b l m : ℕ) := Index a b l m → Ext a b
abbrev SpecVec (a b l m : ℕ) := Index a b l m → K a b

def value (z : T a b → Ext a b) (f : Vect a b l m) (p : O a) (q : O b) (t : T a b) :=
  ∑ i, f i * emb a b (x p) ^ i.1.val * emb a b (y q) ^ i.2.1.val * z t ^ i.2.2.val

def Normal (n : ℕ) (f : Vect a b l m) (u : SpecVec a b l m) :=
  ∀ i, Red (eps (K a b) ^ min i.2.2.val n * f i) (u i)

theorem representative {S : Submodule (Ext a b) (Vect a b l m)} {n : ℕ}
    {u : SpecVec a b l m} (h : u ∈ reduced n (fun i => i.2.2.val) S) :
    ∃ f ∈ S, Normal n f u := by
  obtain ⟨g,⟨f,hf,eq⟩,c⟩ := h
  refine ⟨f,hf,?_⟩
  intro i
  have e : eps (K a b) ^ min i.2.2.val n * f i = inc (g i) := congrFun eq i
  rw [e,← c i]
  simpa [Polynomial.coeff_zero_eq_eval_zero] using Red.poly (g i)

theorem vanB {z : T a b → Ext a b} {f : Vect a b l m}
    (hf : f ∈ ker (evalB z l m).mulVecLin) (p : O a) (q : O b) :
    value z f p q (.inr q) = 0 := by
  let U := (evalB z l m).mulVecLin f
  have hU : U = 0 := hf
  have e : value z f p q (.inr q) =
      ∑ r : Fin l, emb a b (x p) ^ r.val * U (q,r) := by
    simp only [U,mulVecLin_apply,mulVec,dotProduct,evalB,of_apply,
      mul_sum,ite_mul,mul_ite,zero_mul,mul_zero]
    rw [sum_comm]
    unfold value
    apply sum_congr rfl
    intro i _
    rw [sum_ite_eq' _ i.1]
    simp only [mem_univ,if_true]
    ring
  simp [e,hU]

abbrev ZVec (a b : ℕ) := Vect a b a (b+1)
variable {f : ZVec a b} {u : Vec0 a b}

theorem lead_eval (h : Normal b f u) (p : O a) (q t : O b) :
    Red (value labB f p q (.inr t)) (atPair (p,q) (p,t) (lead0 u)) := by
  rw [lead0,map_sum]
  apply Red.sum; intro i _
  have z := ((((h i).mul ((Red.const (x p)).pow i.1.val)).mul
    ((Red.const (y q)).pow i.2.1.val)).mul ((Red.const (y t)).pow i.2.2.val)).mul
      (eps_red.pow (i.2.2.val-b))
  convert z using 1
  · change f i * emb a b (x p) ^ i.1.val * emb a b (y q) ^ i.2.1.val *
      (eps (K a b) * emb a b (y t)) ^ i.2.2.val = _
    have eq : eps (K a b)^i.2.2.val =
        eps (K a b) ^ min i.2.2.val b * eps (K a b)^(i.2.2.val-b) := by
      rw [← pow_add,show min i.2.2.val b + (i.2.2.val-b) = i.2.2.val by omega]
    rw [mul_pow,eq];ring
  by_cases m : i.2.2.val ≤ b
  · simp [m,at_mono,Nat.sub_eq_zero_of_le m,mul_assoc]
  simp [m,zero_pow (by omega : i.2.2.val-b ≠ 0)]

theorem wide_eval (h : Normal b f u) (p s : O a) (q : O b) :
    Red (eps (K a b)^b * emb a b (x s) ^ (a+b) * value labB f p q (.inl s))
      (atPair (p,q) (s,q) (wide0 u)) := by
  rw [wide0,map_sum,value,mul_sum]
  apply Red.sum; intro i _
  have z := ((((h i).mul ((Red.const (x p)).pow i.1.val)).mul
    ((Red.const (y q)).pow i.2.1.val)).mul ((Red.const (x s)).pow (a+b-i.2.2.val))).mul
      (eps_red.pow (b-i.2.2.val))
  have k := i.2.2.isLt
  convert z using 1
  · change eps (K a b)^b * emb a b (x s) ^ (a+b) *
        (f i * emb a b (x p) ^ i.1.val * emb a b (y q) ^ i.2.1.val *
        (emb a b (x s))⁻¹ ^ i.2.2.val) = _
    have nz := (map_ne_zero_iff _ (emb a b).injective).mpr (x_ne s)
    rw [inv_pow,pow_sub₀ _ nz (by omega : i.2.2.val ≤ a+b)]
    have eq : eps (K a b)^b = eps (K a b) ^ min i.2.2.val b * eps (K a b)^(b-i.2.2.val) := by
      rw [← pow_add,show min i.2.2.val b + (b-i.2.2.val) = b by omega]
    rw [eq];ring
  by_cases m : b ≤ i.2.2.val
  · simp [m,at_mono,Nat.sub_eq_zero_of_le m,mul_assoc]
  simp [m,zero_pow (by omega : b-i.2.2.val ≠ 0)]

#print axioms lead_eval
#print axioms wide_eval

def base (G : B1 a b 1) (t : T a b) (p : O a) (q : O b) (e g : ℕ) :=
  weight x p * weight y q * mask G 0 p q t * x p ^ e * y q ^ g

def raw (G : B1 a b 1) (z : T a b → Ext a b) (v : Vect a b l m) (e g h : ℕ) :=
  ∑ p : O a, ∑ q : O b, ∑ t : T a b, emb a b (base G t p q e g) *
    (weight z t * z t ^ h * value z v p q t)

theorem raw_eval (G : B1 a b 1) (z : T a b → Ext a b) (v : Vect a b l m)
    (e : Fin L) (g : Fin N) (h : Fin (a+b+1)) :
    (moment G z l m L N).mulVecLin v (e,g,h) = raw G z v e.val g.val h.val := by
  simp only [mulVecLin_apply,mulVec,dotProduct,moment,of_apply,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro p _
  rw [sum_comm]
  apply sum_congr rfl; intro q _
  rw [sum_comm]
  apply sum_congr rfl; intro t _
  simp only [base,value,mul_sum,pow_add,weight,map_mul,map_pow,map_prod,map_inv₀,map_add,
    Function.comp_apply]
  apply sum_congr rfl;intro i _
  ring

theorem raw_multiplier {G : B1 a b 1} (hf : f ∈ spaceB G 0) :
    ∃ d : O a × Fin b → Ext a b, ∀ (e : Fin (a+1)) (g : Fin b) (h : Fin (a+b+1)),
      raw G labB f e.val g.val h.val =
      ∑ s : O a, emb a b (x s) ^ e.val * (emb a b (x s))⁻¹ ^ h.val * d (s,g) := by
  obtain ⟨d,k⟩ := hf.2
  simp only [Nat.add_zero,Nat.sub_zero] at k
  refine ⟨d,?_⟩
  intro e g h
  rw [← raw_eval G labB f e g h,← k]
  simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply,evalA,of_apply]
  simp [labB,Fintype.sum_prod_type,ite_mul]

#print axioms raw_multiplier

