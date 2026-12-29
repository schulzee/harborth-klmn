import PoleCoefficientsLimit
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset Polynomial
noncomputable section
variable {K : Type} [Field K] {a d L : ℕ}

lemma inverse_transcendental (K : Type) [Field K] :
    Transcendental K ((inc K X)⁻¹) := by
  have hx : Transcendental K (inc K X) := by
    unfold inc
    rw [transcendental_algebraMap_iff (IsFractionRing.injective K[X] (Rat K))]
    exact Polynomial.transcendental_X K
  rwa [Transcendental,IsAlgebraic.inv_iff]

lemma shifted_map (m n : ℕ) :
    ∃ φ : FieldOf m n →+* Rat (FieldOf m n),
      (∀ i, φ (rows m n i) = base (FieldOf m n) (rows m n i) + (inc (FieldOf m n) X)⁻¹) ∧
      (∀ i, φ (cols m n i) = base (FieldOf m n) (cols m n i)) := by
  let K := FieldOf m n
  let A := MvPolynomial (Fin (m+n)) (ZMod 2)
  let labels : Fin (m+n) → K[X] := Fin.addCases
    (fun i => C (rows m n i) + X) (fun i => C (cols m n i))
  let g : A →+* K[X] :=
    MvPolynomial.eval₂Hom (C.comp ((algebraMap A K).comp MvPolynomial.C)) labels
  have section_eq : (evalRingHom (0 : K)).comp g = algebraMap A K := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [g]
    intro v
    cases v using Fin.addCases <;> simp [g,labels,rows,cols,genNodes,K,A]
  have inj : Function.Injective g := by
    apply Function.Injective.of_comp (g := g) (f := evalRingHom (0 : K))
    change Function.Injective ((evalRingHom (0 : K)).comp g)
    rw [section_eq]; exact IsFractionRing.injective _ _
  let f := (aeval ((inc K X)⁻¹) : K[X] →ₐ[K] Rat K).toRingHom
  have hi : Function.Injective (f.comp g) :=
    (transcendental_iff_injective.mp (inverse_transcendental K)).comp inj
  have hg (v : Fin (m+n)) : g (MvPolynomial.X v) = labels v := by simp [g,K,A]
  have hc (x : K) : f (C x) = base K x := by
    change aeval ((inc K X)⁻¹) (C x) = _
    rw [aeval_C,IsScalarTower.algebraMap_apply K K[X] (Rat K)]; rfl
  have ht : f X = (inc K X)⁻¹ := aeval_X _
  refine ⟨IsFractionRing.lift hi,?_,?_⟩
  · intro i
    rw [rows,genNodes,IsFractionRing.lift_algebraMap,RingHom.comp_apply,hg]
    unfold labels
    rw [Fin.addCases_left,map_add,hc,ht]
    rfl
  · intro i
    rw [cols,genNodes,IsFractionRing.lift_algebraMap,RingHom.comp_apply,hg]
    unfold labels
    rw [Fin.addCases_right,hc]
    rfl
variable (D : Odd a d)

theorem transfer (hx : D.x = rows _ _) (hu : D.u = cols _ _)
    (bin : ∀ p i q j, D.lift p i q j ^ 2 = D.lift p i q j)
    (J : Coeff (FieldOf (2*a+1) (2*d)) a d L) (ne : J ≠ 0)
    (hJ : J ∈ D.space a d L 1) (low : Low J) :
    ∃ b : Shape a d L → FieldOf (2*a+1) (2*d), b ≠ 0 ∧ Check D L (RingHom.id _) (family 0 b) := by
  let K := FieldOf (2*a+1) (2*d)
  obtain ⟨φ,fx,fu⟩ := shifted_map (2*a+1) (2*d)
  have bx (p) : φ (D.x p) = base K (D.x p) + (inc K X)⁻¹ := by rw [hx]; exact fx _
  have bu (j) : φ (D.u j) = base K (D.u j) := by rw [hu]; exact fu _
  have bl (p i q j) : φ (D.lift p i q j) = base K (D.lift p i q j) := by
    have eq : D.lift p i q j * (D.lift p i q j - 1) = 0 := by
      rw [mul_sub,mul_one,← sq,bin,sub_self]
    rcases mul_eq_zero.mp eq with e|e
    · rw [e,map_zero,map_zero]
    · rw [sub_eq_zero.mp e,map_one,map_one]
  let I := fun z => φ (J z)
  have hI : Low I := by
    intro z hz; exact low z (fun e => hz (by simp [I,e]))
  have ht : inc K X ≠ 0 := (map_ne_zero_iff (inc K) (inject K)).mpr X_ne_zero
  obtain ⟨c,eq⟩ := shift_exists (inc K X) ht I hI
  apply specialize D c
  · intro z
    have w : shiftRows (inc K X)⁻¹ (EvenStage.eval I) = 0 := by
      rw [← eq,z]; simp [family]
    let G : Data (Rat K) (2*a+1) (2*d) :=
      ⟨φ ∘ D.x,φ ∘ D.u,φ.injective.comp D.hx,φ.injective.comp D.hu,D.bit,0⟩
    have hz : EvenStage.eval I = 0 := by
      funext u s v y
      have e := congrFun (congrFun (congrFun (congrFun w u) (s-(inc K X)⁻¹)) v) (y-(inc K X)⁻¹)
      simpa [shiftRows] using e
    have e := zero_of_eval G hz
    apply ne; funext z; exact φ.injective ((congrFun e z).trans (map_zero φ).symm)
  rw [eq]
  exact shift_check D φ (base K) _ bx bu bl J hJ

#print axioms transfer
end
end Harborth.PoleCoefficients
