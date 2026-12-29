import PencilSpectralInterpolate
import PencilProjective
namespace Harborth.BasePaper.Pencil.Spectrum
open Harborth.Upper Harborth.Ribbon
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a b c : ℕ}

abbrev Vertex (a b c : ℕ) := V (2*a+1) (2*b+1) (2*c+1)
abbrev Drawing (a b c : ℕ) := TripArc.Stars (2*a+1) (2*b+1) (2*c+1)
abbrev Id (a b c : ℕ) := Fin (h a b c)
abbrev Z (K : Type) (a b c : ℕ) := Tensor K (h a b c)
abbrev Space (K : Type) (a b c : ℕ) := Vec K (h a b c)
abbrev End (K : Type) [Field K] (a b c : ℕ) := Module.End K (Space K a b c)

variable (L : Labels K a b c) (D : Drawing a b c) (z : Z K a b c) (v : Vertex a b c)
abbrev X := row L a b c
def Q (e d : E a b c) := pairing z (X L e) (X L d)
def W (e : E a b c) := if incident v e then μ L e else 0
def α (e : E a b c) := μ L e * Q L z e e
def LocalTests :=
  ∀ v f, starBilin L D c c (cap a b c v) (cap a b c v) v (push (restrict L a b c v) z) f = 0

omit [CharP K 2] in
lemma matrixUnit {n : ℕ} (i j : Fin n) (x y : Vec K n) :
    pairing (Matrix.single i j 1) x y = x i * y j := by
  simp [pairing,Matrix.single_apply,ite_mul,ite_and]

lemma alternates (hz : LocalTests L D z) (i j : Id a b c) :
    (∑ e, ∑ d, if ordered D v e d then
      μ L e * μ L d * (X L e i * X L d j + X L d i * X L e j) * Q L z d e else 0) = 0 := by
  let f := symmMap K _ (Matrix.single i j 1)
  let g := branch a b c (restrictAll L a b c f) v
  refine Eq.trans ?_ (hz v g)
  unfold starBilin
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
  split
  · rename_i ho
    have he := restriction_eval L a b c f ho.1 ho.2.1
    unfold atStar atPair at he
    rw [vec_pair L (a:=a) (b:=b) (c:=c)] at he
    unfold f at he
    rw [pair_J,matrixUnit,matrixUnit] at he
    rw [← he,Q,restrict_pair L v z ho.2.1 ho.1]
    unfold g f lambda
    ring
  · rfl

omit [CharP K 2] in
lemma at_vertex {y : E a b c → K} :
    Test L y ↔ ∀ v i, ∑ e, W L v e * y e * X L e i = 0 := by
  have eq (u : Mon a b c) (v : Vertex a b c) :
      (∑ e, if PL.first e = v then μ L e * y e * ev L u e else 0) +
      (∑ e, if PL.lastV e = v then μ L e * y e * ev L u e else 0) =
      ∑ e, W L v e * y e * ev L u e := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have ne : (ends e).1 ≠ (ends e).2 := fun h => edge_color e (congrArg color h)
    simp only [W,incident,PL.first,PL.lastV]
    by_cases p : (ends e).1 = v
    · subst v; simp [ne.symm]
    by_cases q : (ends e).2 = v
    · subst v; simp [ne]
    simp [p,q,Ne.symm p,Ne.symm q]
  constructor
  · intro h v i
    exact (eq (monIdx a b c i) v).symm.trans (h _ v)
  · intro h u v
    obtain ⟨i,rfl⟩ := (monIdx a b c).surjective u
    rw [eq]
    exact h v i

lemma xcycle (i j : Id a b c) : ∑ e, W L v e * X L e i * X L e j = 0 := by
  have ht : Test L (fun e => X L e i) :=
    fun u => product_cycle L (a:=a) (b:=b) (c:=c) (A:=a) (B:=b) (C:=c)
      (by omega) (by omega) (by omega) (monIdx a b c i) u
  exact (at_vertex L).mp ht v j

lemma total (i j : Id a b c) :
    ∑ e, ∑ d, W L v e * W L v d * (X L e i * X L d j) * Q L z e d = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  simp only [Q,pairing,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s _
  rw [← mul_zero (W L v e * X L e i * z r s * X L e r),← xcycle L v j s,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

#print axioms alternates
#print axioms total
end
end Harborth.BasePaper.Pencil.Spectrum
