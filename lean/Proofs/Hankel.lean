import Mathlib
import TransitiveDetector

/-! Partial Lagrange moments on independent nodes (card #200).
Choose t of the summands, write their contribution as Vᵀ D⁻¹ V, and
clear the other denominators separately. Multiplication by D adj(Vᵀ)
leaves a polynomial matrix. On colliding each chosen node with a distinct
node outside the sum, D vanishes and the remainder is a nonzero scalar
multiple of the Vandermonde matrix. -/
namespace Harborth.Hankel
open Matrix Finset Harborth.Paper1
noncomputable section
variable {N t d : ℕ} {K : Type} [Field K] {R S : Type} [CommRing R] [CommRing S]

def moment (w : Fin N → K) (A : Finset (Fin N)) (t : ℕ) : Matrix (Fin t) (Fin t) K :=
  Matrix.of fun i j => ∑ a ∈ A, lagrangeWeight w a * w a ^ (i.val + j.val)

def den (w : Fin N → R) (i : Fin N) := ∏ j ∈ univ.erase i, (w i - w j)

def remMat (w : Fin N → R) (B : Finset (Fin N)) (t : ℕ) : Matrix (Fin t) (Fin t) R :=
  Matrix.of fun i j => ∑ a ∈ B, (∏ b ∈ B.erase a, den w b) * w a ^ (i.val + j.val)

def cleared (w : Fin N → R) (B : Finset (Fin N)) (e : Fin t → Fin N) :=
  let V := vandermonde (w ∘ e)
  diagonal (den w ∘ e) * Vᵀ.adjugate * remMat w B t +
    ((∏ b ∈ B, den w b) * V.det) • V

lemma den_map (φ : R →+* S) (w : Fin N → R) (i : Fin N) :
    φ (den w i) = den (φ ∘ w) i := by simp [den]

lemma cleared_map (φ : R →+* S) (w : Fin N → R) (B : Finset (Fin N)) (e : Fin t → Fin N) :
    φ.mapMatrix (cleared w B e) = cleared (φ ∘ w) B e := by
  have h1 : φ.mapMatrix (diagonal (den w ∘ e)) = diagonal (den (φ ∘ w) ∘ e) := by
    ext i j
    by_cases h : i = j <;> simp [RingHom.mapMatrix_apply,h,den_map]
  have h2 : φ.mapMatrix (remMat w B t) = remMat (φ ∘ w) B t := by
    ext i j
    simp [RingHom.mapMatrix_apply,remMat,den_map]
  have h3 : φ.mapMatrix (vandermonde (w ∘ e)) = vandermonde ((φ ∘ w) ∘ e) := by
    ext i j
    simp [RingHom.mapMatrix_apply,vandermonde_apply]
  have h4 : φ.mapMatrix (vandermonde (w ∘ e))ᵀ = (vandermonde ((φ ∘ w) ∘ e))ᵀ :=
    congrArg Matrix.transpose h3
  unfold cleared
  dsimp only
  rw [map_add, map_mul, map_mul, h1,h2,φ.map_adjugate,h4]
  congr 1
  conv_rhs => rhs; rw [← h3]
  ext i j
  simp [RingHom.mapMatrix_apply,φ.map_det,den_map,h3]

lemma den_ne {w : Fin N → K} (hw : Function.Injective w) (i : Fin N) : den w i ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ h => sub_ne_zero.mpr (hw.ne (mem_erase.mp h).1.symm)

lemma rem_eq {w : Fin N → K} (hw : Function.Injective w) (B : Finset (Fin N)) :
    remMat w B t = (∏ b ∈ B, den w b) • moment w B t := by
  ext i j
  simp only [remMat,moment,of_apply,Matrix.smul_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [← prod_erase_mul B _ ha,show lagrangeWeight w a = (den w a)⁻¹ from rfl]
  have := den_ne hw a
  field_simp

lemma split_eq (w : Fin N → K) (A : Finset (Fin N)) (e : Fin t → Fin N)
    (he : Function.Injective e) (ha : ∀ i, e i ∈ A) :
    moment w A t = moment w (A \ univ.image e) t +
      (vandermonde (w ∘ e))ᵀ * diagonal (lagrangeWeight w ∘ e) * vandermonde (w ∘ e) := by
  have h : univ.image e ⊆ A := by
    intro a h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ha i
  ext i j
  simp only [moment,of_apply,Matrix.add_apply,Matrix.mul_apply,diagonal_apply, mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,
    transpose_apply,vandermonde_apply,Function.comp_apply]
  rw [← sum_sdiff h,sum_image he.injOn]
  congr 1
  exact sum_congr rfl fun k _ => by rw [pow_add]; ring

lemma clear_eq {w : Fin N → K} (hw : Function.Injective w)
    (A : Finset (Fin N)) (e : Fin t → Fin N) (he : Function.Injective e) (ha : ∀ i, e i ∈ A) :
    cleared w (A \ univ.image e) e =
      diagonal (den w ∘ e) * (vandermonde (w ∘ e))ᵀ.adjugate *
      ((∏ b ∈ A \ univ.image e, den w b) • moment w A t) := by
  have cancel : diagonal (den w ∘ e) * diagonal (lagrangeWeight w ∘ e) = 1 := by
    rw [diagonal_mul_diagonal]
    simp only [Function.comp_apply,show lagrangeWeight w = fun i => (den w i)⁻¹ from rfl,
      mul_inv_cancel₀ (den_ne hw _),diagonal_one]
  unfold cleared
  dsimp only
  rw [rem_eq hw,split_eq w A e he ha,smul_add,Matrix.mul_add]
  congr 1
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (_ᵀ),
    adjugate_mul,det_transpose,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    cancel,Matrix.smul_mul,Matrix.one_mul,smul_smul]

variable [Algebra (ZMod 2) K]

lemma det_specialize (w : Fin N → K) (hw : AlgebraicIndependent (ZMod 2) w)
    (B : Finset (Fin N)) (e : Fin t → Fin N) (y : Fin N → K)
    (h : (cleared y B e).det ≠ 0) : (cleared w B e).det ≠ 0 := by
  let X : Fin N → MvPolynomial (Fin N) (ZMod 2) := MvPolynomial.X
  have ev (z : Fin N → K) : MvPolynomial.aeval z (cleared X B e).det = (cleared z B e).det := by
    let φ := (MvPolynomial.aeval z : MvPolynomial (Fin N) (ZMod 2) →ₐ[ZMod 2] K).toRingHom
    have eq : φ ∘ X = z := by funext i; simp [φ,X]
    change φ _ = _
    rw [φ.map_det,cleared_map,eq]
  intro h0
  have hz : (cleared X B e).det = 0 := by
    apply hw
    rw [ev,map_zero,h0]
  exact h (by rw [← ev y,hz,map_zero])

lemma pick (A : Finset (Fin N)) (ha : t ≤ A.card) :
    ∃ e : Fin t → Fin N, Function.Injective e ∧ ∀ i, e i ∈ A := by
  obtain ⟨e⟩ : Nonempty (Fin t ↪ A) :=
    Function.Embedding.nonempty_of_card_le (by simpa using ha)
  exact ⟨fun i => e i, Subtype.val_injective.comp e.injective, fun i => (e i).property⟩

theorem generic (w : Fin N → K) (hw : AlgebraicIndependent (ZMod 2) w)
    (A : Finset (Fin N)) (ha : t ≤ A.card) (hb : t ≤ Aᶜ.card) :
    (moment w A t).det ≠ 0 := by
  classical
  obtain ⟨e,he,ea⟩ := pick A ha
  obtain ⟨b,hb,ba⟩ := pick Aᶜ hb
  let B := A \ univ.image e
  let y (j : Fin N) := if h : ∃ i, b i = j then w (e h.choose) else w j
  have fixed (j) (hj : j ∈ A) : y j = w j := by
    apply dif_neg
    rintro ⟨i,rfl⟩
    exact (mem_compl.mp (ba i)) hj
  have moved (i) : y (b i) = w (e i) := by
    have h : ∃ k, b k = b i := ⟨i,rfl⟩
    unfold y
    rw [dif_pos h,hb h.choose_spec]
  have z : den y ∘ e = 0 := by
    funext i
    have ne : b i ≠ e i := fun h => mem_compl.mp (ba i) (h.symm ▸ ea i)
    exact prod_eq_zero (mem_erase.mpr ⟨ne,mem_univ _⟩)
      (sub_eq_zero.mpr ((fixed _ (ea i)).trans (moved i).symm))
  have nonzero : (∏ j ∈ B, den y j) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j hj
    obtain ⟨ja,je⟩ := mem_sdiff.mp hj
    apply prod_ne_zero_iff.mpr
    intro r hr
    apply sub_ne_zero.mpr
    rw [fixed j ja]
    unfold y
    split
    · next h => exact fun h' => je (mem_image.mpr ⟨h.choose,mem_univ _,(hw.injective h').symm⟩)
    · exact hw.injective.ne (mem_erase.mp hr).1.symm
  have v : (vandermonde (y ∘ e)).det ≠ 0 := by
    rw [show y ∘ e = w ∘ e from funext fun i => fixed _ (ea i)]
    exact det_vandermonde_ne_zero_iff.mpr (hw.injective.comp he)
  have good : (cleared w B e).det ≠ 0 := by
    apply det_specialize w hw B e y
    have zz : diagonal (0 : Fin t → K) = 0 := by ext; simp [diagonal_apply]
    simp only [cleared,z,zz,zero_mul,zero_add,det_smul]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero nonzero v)) v
  unfold B at good
  rw [clear_eq hw.injective A e he ea,det_mul,det_smul] at good
  exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp good).2).2


def complete (j : Fin d) (x : Fin j.val → K) (r : Fin d) :=
  (if h : r.val < j.val then x ⟨r.val,h⟩ else 0) + (if r = j then 1 else 0)

omit [Algebra (ZMod 2) K] in
lemma complete_sum (j : Fin d) (x : Fin j.val → K) (v : K) :
    (∑ r : Fin d, complete j x r * v ^ r.val) =
    (∑ k : Fin j.val, x k * v ^ k.val) + v ^ j.val := by
  simp only [complete,add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  congr 1
  let f (k : Fin j.val) : Fin d := ⟨k.val,k.isLt.trans j.isLt⟩
  have inj : Function.Injective f := fun i k h => Fin.ext (congrArg (@Fin.val d) h)
  rw [← sum_subset (s₁ := univ.image f) (subset_univ _),sum_image inj.injOn]
  · exact sum_congr rfl fun k _ => by simp [f,k.isLt]
  · intro r _ hr
    have h : ¬ r.val < j.val := fun u => hr (mem_image.mpr ⟨⟨r.val,u⟩,mem_univ _,rfl⟩)
    simp [h]

theorem orthogonal (w : Fin N → K) (hw : AlgebraicIndependent (ZMod 2) w)
    (A : Finset (Fin N)) (ha : d-1 ≤ A.card) (hb : d-1 ≤ Aᶜ.card) :
    ∃ π : Fin d → Fin d → K, (∀ i, π i i = 1) ∧ (∀ i j, i < j → π i j = 0) ∧
      ∀ i j : Fin d, i < j → ∑ a ∈ A, lagrangeWeight w a * w a ^ i.val *
        (∑ r : Fin d, π j r * w a ^ r.val) = 0 := by
  let b (j : Fin d) (i : Fin j.val) :=
    -(∑ a ∈ A, lagrangeWeight w a * w a ^ (i.val + j.val))
  have solv (j : Fin d) : ∃ x : Fin j.val → K, moment w A j.val *ᵥ x = b j := by
    apply mulVec_surjective_iff_isUnit.mpr
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    exact isUnit_iff_ne_zero.mpr (generic w hw A (by omega) (by omega))
  choose x hx using solv
  refine ⟨fun j => complete j (x j),fun i => by simp [complete],?_,?_⟩
  · intro i j ij
    simp [complete,ij.ne',not_lt.mpr (show i.val ≤ j.val from ij.le)]
  intro i j hij
  simp_rw [complete_sum, mul_add, sum_add_distrib,Finset.mul_sum]
  rw [sum_comm]
  have c := congrFun (hx j) ⟨i.val,hij⟩
  simp only [mulVec,dotProduct,moment,of_apply,b,Finset.sum_mul] at c
  apply eq_neg_iff_add_eq_zero.mp
  convert c using 1
  · refine sum_congr rfl fun k _ => sum_congr rfl fun a _ => ?_
    rw [pow_add]
    ring
  · simp only [pow_add,mul_assoc]

/- At the full side size the Vandermonde factorization is already
square. In particular the odd larger side needs no extra node. -/
omit [Algebra (ZMod 2) K] in
theorem full (w : Fin N → K) (hw : Function.Injective w)
    (A : Finset (Fin N)) (ha : t = A.card) : (moment w A t).det ≠ 0 := by
  obtain ⟨e,he,ea⟩ := pick A ha.le
  have eq : univ.image e = A := by
    apply eq_of_subset_of_card_le
    · intro j h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact ea i
    · rw [card_image_of_injective _ he,card_univ,Fintype.card_fin,ha]
  have zero : moment w ⊥ t = 0 := by ext; simp [moment]
  have hv : (vandermonde (w ∘ e)).det ≠ 0 :=
    det_vandermonde_ne_zero_iff.mpr (hw.comp he)
  rw [split_eq w A e he ea,eq,sdiff_self,zero,zero_add,det_mul,det_mul,det_transpose,
    det_diagonal]
  exact mul_ne_zero (mul_ne_zero hv
    (prod_ne_zero_iff.mpr fun i _ => lagrangeWeight_ne_zero hw (e i))) hv

#print axioms generic
#print axioms orthogonal
#print axioms full
end
end Harborth.Hankel
