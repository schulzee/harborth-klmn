import BaseFace
import BaseTensor
import BasePairs
import BaseArithmetic

/-! Interfaces to the geometric part of Theorem 1.1, with all rank
inequalities and numerical dimension identities checked below. -/
namespace Harborth.BasePaper
open Module LinearMap Harborth.Chain Harborth.MainConjecture

/-- Coordinates after choosing bases. p and q are exterior-square dimensions,
d is dim Q, u counts all local restriction coordinates, w the crossings.
A combines R_P and X_P. B combines Y and the negative weighted X_Q J.
The joint kernel assertions are required only under the indicated I inputs. -/
structure Witness (K : Type) [Field K] [CharP K 2] (p q d u w : ℕ) where
  e : ℕ
  X : Matrix (Fin e) (Fin d) K
  μ : Vec K e
  evalInj : Function.Injective X.mulVec
  weights : ∀ i, μ i ≠ 0
  dimQ : d.choose 2 = q
  RP : Vec K p →ₗ[K] Vec K u
  XP : Vec K p →ₗ[K] Vec K w
  uQ : ℕ
  RQ : (AltIndex d → K) →ₗ[K] Vec K uQ
  XQ : (AltIndex d → K) →ₗ[K] Dual K (Vec K w)
  Y : Tensor K d →ₗ[K] Dual K (Vec K u)
  balance : ∀ x t, Y t (RP x) = XQ (symmMap K d t) (XP x)
  kernelP : ∀ x, RP x = 0 → XP x = 0 → x = 0
  kernelQ : ∀ y, RQ y = 0 → XQ y = 0 → y = 0
  star : ∀ t, Y t = 0 → weighted X μ t = 0 → RQ (symmMap K d t) = 0

variable {K : Type} [Field K] [CharP K 2] {p q d u w : ℕ}

noncomputable abbrev Witness.A (W : Witness K p q d u w) := W.RP.prod W.XP

noncomputable def Witness.B (W : Witness K p q d u w) :
    Tensor K d →ₗ[K] Dual K (Vec K u × Vec K w) where
  toFun t := (W.Y t).coprod (-W.XQ (symmMap K d t))
  map_add' := by
    intros; apply LinearMap.ext; intro x
    simp only [coprod_apply,map_add,LinearMap.add_apply,LinearMap.neg_apply]; abel
  map_smul' := by
    intros; apply LinearMap.ext; intro x
    simp only [coprod_apply,map_smul,LinearMap.smul_apply,LinearMap.neg_apply,RingHom.id_apply,smul_add,smul_neg]

theorem Witness.pair (W : Witness K p q d u w) (x : Vec K p) (t : Tensor K d) :
    W.B t (W.A x) = 0 := by
  change W.Y t (W.RP x) + -(W.XQ (symmMap K d t) (W.XP x)) = 0
  rw [W.balance,add_neg_cancel]

theorem Witness.inj (W : Witness K p q d u w) : Function.Injective W.A := by
  apply ker_eq_bot.mp
  apply ker_eq_bot'.mpr
  intro x h
  exact W.kernelP x (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem Witness.bzero (W : Witness K p q d u w) {t : Tensor K d} (hb : W.B t = 0) :
    W.Y t = 0 ∧ W.XQ (symmMap K d t) = 0 := by
  constructor
  · apply LinearMap.ext; intro x
    have h := LinearMap.congr_fun hb (x,0)
    change W.Y t x + -(W.XQ (symmMap K d t) 0) = 0 at h
    simpa using h
  · apply LinearMap.ext; intro x
    have h := LinearMap.congr_fun hb (0,x)
    change W.Y t 0 + -(W.XQ (symmMap K d t) x) = 0 at h
    simpa using h

noncomputable abbrev Witness.α (W : Witness K p q d u w) := weighted W.X W.μ

noncomputable def Witness.diag (W : Witness K p q d u w) := (ker W.B).map W.α

theorem Witness.bound (W : Witness K p q d u w) :
    p + q + d ≤ u + w + finrank K W.diag := by
  have incl : range (W.α.comp (squares K d)) ≤ (ker (symmMap K d)).map W.α := by
    rintro _ ⟨x,rfl⟩
    exact ⟨squares K d x,squaresSymm x,rfl⟩
  have sqdim := Submodule.finrank_mono incl
  rw [finrank_range_of_inj (weightedInj W.X W.μ W.evalInj W.weights), finrank_pi, Fintype.card_fin] at sqdim
  have b := master W.A W.B (symmMap K d) W.α ⊥ d (finrank K W.diag) W.pair symmSurj sqdim
    (fun t hb ha => W.kernelQ _ (W.star t (W.bzero hb).1 ha) (W.bzero hb).2) le_rfl
  rw [ker_eq_bot.mpr W.inj] at b
  simpa only [Vec,altCard,W.dimQ,finrank_prod,finrank_pi,Fintype.card_fin,finrank_bot,Nat.add_zero] using b

abbrev AData (K : Type) [Field K] [CharP K 2] (a b c w : ℕ) :=
  Witness K (T a b (c+1)) (T a b c) (h a b c)
    (U a b (c+1) (2*a+1) (2*b+1) (2*(c+1))) w

abbrev BData (K : Type) [Field K] [CharP K 2] (a b c w : ℕ) :=
  Witness K (T a b (c+1)) (T a (b+1) c) (h a (b+1) c)
    (U a b (c+1) (2*a+1) (2*(b+1)) (2*(c+1))) w

abbrev CData (K : Type) [Field K] [CharP K 2] (a b c w : ℕ) :=
  Witness K (T a b c) (T a b c) (h a b c)
    (U a b c (2*a+1) (2*b+1) (2*c+1)) w

theorem boundA {a b c} (W : AData K a b c w) (zero : ∀ t, W.Y t = 0 → W.α t = 0) :
    H (2*a+1) (2*b+1) (2*(c+1)) ≤ w := by
  have bot : W.diag = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨t,ht,rfl⟩
    exact zero t (W.bzero ht).1
  have r := W.bound
  rw [bot,finrank_bot] at r
  have eq := twoOdd a b c
  omega

theorem boundB {a b c} (W : BData K a b c w) (pairs : Opposite W.diag ((2*a+1)*(c+1))) :
    H (2*a+1) (2*(b+1)) (2*(c+1)) ≤ w := by
  have l := oppositeDim W.diag pairs
  have r := W.bound
  replace r := r.trans (Nat.add_le_add_left l _)
  have eq := oneOdd a b c
  omega

theorem boundC [Infinite K] {a b c} (W : CData K a b c w)
    (F : Type) (faces : ∀ v : W.diag, FaceData (Vec K (h a b c)) F v.val) :
    H (2*a+1) (2*b+1) (2*c+1) ≤ w := by
  have l := faceDim W.diag faces
  rw [finrank_pi, Fintype.card_fin] at l
  have r := W.bound
  replace r := r.trans (Nat.add_le_add_left l _)
  have eq := allOdd a b c
  omega

/-- Remaining obligations for the projective constructions. Field and face
types may depend on the drawing. AData uses the paper order odd,odd,even. -/
structure Geometry (G : Triple (ℕ → Prop)) (I : Triple Prop) : Prop where
  swap : ∀ {l m n w}, G l m n w → G m l n w
  rev : ∀ {l m n w}, G l m n w → G n m l w
  restrict : ∀ {l m n w}, E l → E m → E n → G l m n w →
    ∃ S : IndepPairCrossingSystem l m n, S.total = w ∧
      (∀ u, G (l-1) m n (S.delA u)) ∧ (∀ v, G l (m-1) n (S.delB v)) ∧
      (∀ t, G l m (n-1) (S.delC t))
  symI : ∀ {x y z}, O x → E y → O z → I x y z → I z y x
  two : ∀ {a b c w}, G (2*a+1) (2*b+1) (2*(c+1)) w → I (2*a+1) (2*(c+1)) (2*b+1) →
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (W : AData K a b c w), ∀ t, W.Y t = 0 → W.α t = 0
  one : ∀ {a b c w}, G (2*a+1) (2*(b+1)) (2*(c+1)) w →
    I (2*a+1) (2*(c+1)) (2*b+1) → I (2*a+1) (2*(b+1)) (2*c+1) →
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (W : BData K a b c w), Nonempty (Opposite W.diag ((2*a+1)*(c+1)))
  three : ∀ {a b c w}, 0 < c → G (2*a+1) (2*b+1) (2*c+1) w → I (2*a+1) (2*c) (2*b+1) →
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (_ : Infinite K) (W : CData K a b c w) (F : Type),
      Nonempty (∀ v : W.diag, FaceData (Vec K (h a b c)) F v.val)

lemma oddRep {x} (o : O x) : ∃ a, x = 2*a+1 := ⟨x/2,by omega⟩
lemma evenRep {x} (e : E x) : ∃ a, x = 2*(a+1) := ⟨x/2-1,by omega⟩

theorem Geometry.model {G I} (D : Geometry G I) : Model G I where
  swap := D.swap
  rev := D.rev
  restrict := D.restrict
  symI := D.symI
  a := by
    intro x y z hx hy hz i w g
    obtain ⟨a,rfl⟩ := oddRep hx
    obtain ⟨b,rfl⟩ := oddRep hz
    obtain ⟨c,rfl⟩ := evenRep hy
    obtain ⟨K,inst,ch,W,hz'⟩ := D.two (D.swap (D.rev (D.swap g))) i
    rw [H_comm_12,H_comm_13,H_comm_12]
    exact boundA W hz'
  b := by
    intro x y z hx hy hz i j w g
    obtain ⟨a,rfl⟩ := oddRep hx
    obtain ⟨b,rfl⟩ := evenRep hy
    obtain ⟨c,rfl⟩ := evenRep hz
    rw [show 2*(b+1)-1 = 2*b+1 by omega] at i
    rw [show 2*(c+1)-1 = 2*c+1 by omega] at j
    obtain ⟨K,inst,ch,W,⟨pairs⟩⟩ := D.one g i j
    exact boundB W pairs
  c := by
    intro x y z hx hy hz h3 i w g
    obtain ⟨a,rfl⟩ := oddRep hx
    obtain ⟨b,rfl⟩ := oddRep hy
    obtain ⟨c,rfl⟩ := oddRep hz
    rw [Nat.add_sub_cancel] at i
    obtain ⟨K,inst,ch,inf,W,F,⟨faces⟩⟩ := D.three (by omega) g i
    exact boundC W F faces

#print axioms Geometry.model
end Harborth.BasePaper
