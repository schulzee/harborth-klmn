import PencilInterpolation

/-! Canonical projective nodes and finite matrices in the coordinates
of the base-paper rank argument. -/
namespace Harborth.BasePaper.Pencil
open Harborth.Upper
noncomputable section

abbrev Ring3 (l m n : ℕ) := MvPolynomial (V l m n) (ZMod 2)
abbrev Field3 (l m n : ℕ) := FractionRing (Ring3 l m n)

variable {K : Type} [Field K] {l m n a b c : ℕ}

theorem charTwo (l m n : ℕ) : CharP (Field3 l m n) 2 :=
  (RingHom.charP_iff_charP ((algebraMap (Ring3 l m n) (Field3 l m n)).comp (MvPolynomial.C : ZMod 2 →+* Ring3 l m n)) 2).mp inferInstance

theorem infinite (hl : 0 < l) : Infinite (Field3 l m n) := by
  let : Nonempty (V l m n) := ⟨.inl ⟨0,hl⟩⟩
  exact Infinite.of_injective _ (IsFractionRing.injective (Ring3 l m n) (Field3 l m n))

def gen (v : V l m n) : Field3 l m n :=
  algebraMap (Ring3 l m n) (Field3 l m n) (MvPolynomial.X v)

lemma gen_ne (v : V l m n) : gen v ≠ 0 := by
  intro h
  have eq : (MvPolynomial.X v : Ring3 l m n) = 0 :=
    IsFractionRing.injective _ _ (h.trans (map_zero _).symm)
  have := congrArg (MvPolynomial.eval fun _ : V l m n => (1 : ZMod 2)) eq
  simp at this

lemma gen_inj : Function.Injective (@gen l m n) := by
  intro v u h
  have eq : (MvPolynomial.X v : Ring3 l m n) = MvPolynomial.X u :=
    IsFractionRing.injective _ _ h
  by_contra ne
  have := congrArg (MvPolynomial.eval fun i : V l m n => if i = v then (1 : ZMod 2) else 0) eq
  simp [Ne.symm ne] at this

def generic (l m n : ℕ) : Nodes (Field3 l m n) l m n where
  s i := gen (.inl i)
  t j := gen (.inr (.inl j))
  w k := gen (.inr (.inr k))
  hs _ _ h := Sum.inl.inj (gen_inj h)
  ht _ _ h := Sum.inl.inj (Sum.inr.inj (gen_inj h))
  hw _ _ h := Sum.inr.inj (Sum.inr.inj (gen_inj h))
  ns _ := gen_ne _
  nt _ := gen_ne _
  nw _ := gen_ne _
  triple i j k h := by
    unfold gen at h
    rw [← map_mul] at h
    have eq : (MvPolynomial.X (.inl i) : Ring3 l m n) =
        MvPolynomial.X (.inr (.inr k)) * MvPolynomial.X (.inr (.inl j)) :=
      IsFractionRing.injective _ _ h
    have := congrArg (MvPolynomial.eval fun v : V l m n => Sum.elim (fun _ => (1 : ZMod 2)) (fun _ => 0) v) eq
    simp at this

abbrev edgeN (l m n : ℕ) := Fintype.card (Edge l m n)
def edgeIdx (l m n : ℕ) : Fin (edgeN l m n) ≃ Edge l m n := (Fintype.equivFin _).symm
def monIdx (a b c : ℕ) : Fin (h a b c) ≃ Mon a b c := (Fintype.equivFinOfCardEq (mon_card a b c)).symm
variable (L : Nodes K l m n)

def Xmat (a b c : ℕ) : Matrix (Fin (edgeN l m n)) (Fin (h a b c)) K :=
  Matrix.of fun i j => ev L (monIdx a b c j) (edgeIdx l m n i)
def weight : Vec K (edgeN l m n) := μ L ∘ edgeIdx l m n

lemma matrix_eval (f : Vec K (h a b c)) (i) :
    (Xmat L a b c).mulVec f i = evalEdge L (f ∘ (monIdx a b c).symm) (edgeIdx l m n i) := by
  unfold evalEdge Matrix.mulVec dotProduct
  rw [← (monIdx a b c).sum_comp]
  simp only [Xmat,Matrix.of_apply,Function.comp_apply,Equiv.symm_apply_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem matrix_inj [Infinite K] (xcap : b+c < m+n) (ycap : a+c < l+n) (zcap : a+b < l+m) :
    Function.Injective (Xmat L a b c).mulVec := by
  intro f g eq
  have h : f ∘ (monIdx a b c).symm = g ∘ (monIdx a b c).symm := by
    apply eval_inj L xcap ycap zcap
    funext e
    obtain ⟨i,rfl⟩ := (edgeIdx l m n).surjective e
    rw [← matrix_eval, ← matrix_eval,eq]
  exact (monIdx a b c).symm.surjective.injective_comp_right h

theorem diagonal_inj [CharP K 2] [Infinite K]
    (xcap : b+c < m+n) (ycap : a+c < l+n) (zcap : a+b < l+m) :
    Function.Injective ((weighted (Xmat L a b c) (weight L)).comp (squares K (h a b c))) :=
  weightedInj _ _ (matrix_inj L xcap ycap zcap) (fun _ => μ_ne L _)

#print axioms generic
#print axioms matrix_inj
#print axioms diagonal_inj
end
end Harborth.BasePaper.Pencil
