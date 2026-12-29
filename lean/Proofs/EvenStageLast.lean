import EvenStageDescent
import EvenStageDerivative

/-! Card 202, last square in Lemma 5(b,e). At j=L the reciprocal
series has only its constant coefficient. Below d the even column
derivation kills this horizontal square, without a Laurent expansion. -/
namespace Harborth.EvenStage
open Harborth.Paper1 Harborth.Paper2 Harborth.Two Polynomial
noncomputable section
variable {K : Type} [Field K] {a d m n p q r s L : ℕ}

def horizontalSq (x : Fin m → K) (u : Fin n → K) (Y : Fin m → Fin m → Fin n → K) :=
  ∑ b, ∑ c, ∑ i, factor x c b * lagWt u i * Y b c i ^ 2

def liftedRow (T : Fin m → Tournament (Fin n)) (u : Fin n → K)
    (Q : Fin m → K → K → K) : RowArray K m n :=
  fun b i j => tourEntry (K:=K) ((T b).adj i j) * (u i-u j) * Q b (u i) (u j)

lemma rawZ_eq (T : Fin m → Tournament (Fin n)) (x : Fin m → K) (u : Fin n → K)
    (Q : Fin m → K → K → K) (p q t : ℕ) :
    rawZ x u (liftedRow T u Q) p q t = Z T x u Q p q t := by
  simp only [rawZ,Z,powerWeight,liftedRow,response,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

lemma below [CharP K 2] {x : Fin m → K} {u : Fin n → K} (hu : Function.Injective u)
    (B : Axis u x p q) (hp : 2*p < n) (Y : Fin m → Fin m → Fin n → K) :
    B.D (horizontalSq x u Y) = 0 := by
  have dz (i) : B.D (lagWt u i) = 0 := by
    rw [weight_derivative hu hp.le B.D B.even,Nat.cast_mul,CharP.cast_eq_zero K 2,
      if_neg hp.ne,zero_mul,zero_mul,zero_mul,zero_mul,zero_add]
  simp only [horizontalSq,map_sum]
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
    Finset.sum_eq_zero fun i _ => ?_
  rw [B.D.leibniz,deriv_square,B.D.leibniz,dz,factor_constant B.D B.offD]; simp

lemma last_moment [CharP K 2] {x : Fin (2*a) → K} {u : Fin (2*d) → K}
    (hx : Function.Injective x) (hu : Function.Injective u)
    (T : Fin (2*a) → Tournament (Fin (2*d)))
    (Q : Fin (2*a) → K → K → K) (Y : Fin (2*a) → Fin (2*a) → Fin (2*d) → K)
    (sq : rawS x u (liftedRow T u Q) = horizontalSq x u Y)
    {k l : ℕ} (A : Axis x u l k) (B : Axis u x p q)
    (hp : p < d) (hq : q < d) (hk : k < a) (hl : l ≤ a) :
    Z T x u Q p q (k+l) = 0 := by
  have z : A.E (A.D (B.E (B.D (rawS x u (liftedRow T u Q))))) = 0 := by
    rw [sq,below hu B (by omega) Y,map_zero,map_zero,map_zero]
  apply square_injective
  rw [zero_pow (by decide : 2 ≠ 0),← z,← rawZ_eq]
  simp only [rawS,rawZ,map_sum,CharTwo.sum_sq]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (factor x b b) (factor u i j),
    paired B A hu hx (by omega) (by omega) (by omega) (by omega)]
  unfold powerWeight
  rw [pow_add]; ring

abbrev Joint (m n : ℕ) := GenField (m+n) (ZMod 2)
lemma cols_map (m n : ℕ) :
    ∃ φ : GenField n (ZMod 2) →+* Joint m n, φ ∘ genNodes n (ZMod 2) = cols m n := by
  let A := MvPolynomial (Fin n) (ZMod 2)
  let B := MvPolynomial (Fin (m+n)) (ZMod 2)
  let g : A →+* Joint m n := (algebraMap B (Joint m n)).comp
    (MvPolynomial.rename (Fin.natAdd m)).toRingHom
  have inj : Function.Injective g :=
    (IsFractionRing.injective B (Joint m n)).comp
      (MvPolynomial.rename_injective _ (Fin.natAdd_injective _ _))
  refine ⟨IsFractionRing.lift inj,?_⟩
  funext i
  rw [Function.comp_apply,genNodes,IsFractionRing.lift_algebraMap]
  simp [g,cols,genNodes,A,B,MvPolynomial.rename_X]

def HasLastSquare (L : ℕ) (T : Fin (2*a) → Tournament (Fin (2*d)))
    (x : Fin (2*a) → K) (u : Fin (2*d) → K) (J : Table K r s) :=
  (∀ i j, ((J i j).eval X).natDegree < 2*a) ∧
  ∃ (Q : Fin (2*a) → BivPoly K (d-1) (d-2)) (Y : Fin (2*a) → Fin (2*a) → Fin (2*d) → K),
    (∀ b v w, evalBiv (row J (x b)) v w = (v-w)^(L+1) * evalBiv (Q b) v w) ∧
    rawS x u (liftedRow T u (fun b => evalBiv (Q b))) = horizontalSq x u Y

theorem last_stage (T : Fin (2*a) → Tournament (Fin (2*d)))
    (J : Table (Joint (2*a) (2*d)) r s)
    (sq : HasLastSquare L T (rows _ _) (cols _ _) J) :
    LastStage L T (rows _ _) (cols _ _) J := by
  let _ := charP_genField_zmod2 (2*a+2*d)
  obtain ⟨deg,Q,Y,eq,h⟩ := sq
  refine ⟨deg,Q,0,eq,?_⟩
  intro p hp q hq k hk l hl
  obtain ⟨A,B⟩ := genericAxes (2*a) (2*d) l k p q
  have hx : Function.Injective (rows (2*a) (2*d)) :=
    (genNodes_injective _ (ZMod 2)).comp (Fin.castAdd_injective _ _)
  have hu : Function.Injective (cols (2*a) (2*d)) :=
    (genNodes_injective _ (ZMod 2)).comp (Fin.natAdd_injective _ _)
  rw [horizontal_zero _ _ _ _ _ hp,horizontal_zero _ _ _ _ _ hq,zero_add]
  exact last_moment hx hu T _ Y h A B hp hq hk hl

theorem square_descent (hd : 2 ≤ d)
    (T : Fin (2*a) → Tournament (Fin (2*d))) (J : Table (Joint (2*a) (2*d)) r s)
    (stages : ∀ i : ℕ, ∀ P : Table (Joint (2*a) (2*d)) r s,
      (∀ f g, J f g = (X - C X)^i * P f g) →
      P ≠ 0 → HasLastSquare L T (rows _ _) (cols _ _) P) :
    J = 0 := by
  have : Nonempty (Fin (2*a+2*d)) := ⟨⟨0,by omega⟩⟩
  have : Infinite (Joint (2*a) (2*d)) := Infinite.of_injective _
    (IsFractionRing.injective (MvPolynomial (Fin (2*a+2*d)) (ZMod 2)) (Joint (2*a) (2*d)))
  obtain ⟨φ,hφ⟩ := cols_map (2*a) (2*d)
  have hx : Function.Injective (rows (2*a) (2*d)) :=
    (genNodes_injective _ (ZMod 2)).comp (Fin.castAdd_injective _ _)
  apply stage_descent (L:=L) hd φ T _ hx
  rw [hφ]
  exact fun i P h e => last_stage T P (stages i P h e)

#print axioms square_descent
end
end Harborth.EvenStage

