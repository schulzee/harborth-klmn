import EightOriginal
import EvenTranslateMoments
/-! The odd-row version of the fixed-weight shift from EvenGapBridge. -/
namespace Harborth.EvenStage.Eight.Odd
open OrderOne.Shift Polynomial Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] {a d : ℕ} (D : Data K (2*a+1) (2*d))
  (b : Fin (2*a+1)) (c : Fin (2*d))

abbrev Ix (a d : ℕ) := Fin (2*a+1) × Fin (2*d) × Fin (2*a+1) × Fin (2*d)

def ku (i : Ix a d) :=
  lagrangeWeight D.x i.1 * lagrangeWeight D.u i.2.1 *
    lagrangeWeight D.x i.2.2.1 * lagrangeWeight D.u i.2.2.2 *
    (D.x i.1 - D.x i.2.2.1) * (D.u i.2.1 - D.u i.2.2.2) *
    lift D.matrix (root b c) i.1 i.2.1 i.2.2.1 i.2.2.2

def keySum (W : Func K) (r t k l : ℕ) :=
  ∑ i : Ix a d, ku D b c i * (D.u i.2.1)^r * (D.u i.2.2.2)^t *
    (D.x i.1)^k * (D.x i.2.2.1)^l * W (D.u i.2.1) (D.x i.1) (D.u i.2.2.2) (D.x i.2.2.1)

lemma keySum_orig (J : Coeff K a d 2) (r t k l : ℕ) :
    keySum D b c (EvenStage.eval J) r t k l = (D.along (root b c)).key J r t k l := by
  simp only [keySum,Ix,Fintype.sum_prod_type,ku,Data.key,moment,Data.strip,
    Data.along,Data.replaceLift,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

lemma ku_shift (E : Type) [Field E] (φ ψ : K →+* E) (x y : E)
    (hx : ∀ i, φ (D.x i) = ψ (D.x i) + x) (hu : ∀ i, φ (D.u i) = ψ (D.u i) + y)
    (i : Ix a d) : φ (ku D b c i) = ψ (ku D b c i) := by
  have m (p j q k) : φ (D.matrix p j q k) = ψ (D.matrix p j q k) := by
    unfold Data.matrix; split <;> simp
  simp only [ku,lift_root,lagrangeWeight,map_mul,map_add,map_sub,map_inv₀,map_prod,
    hx,hu,m,add_sub_add_right_eq_sub]

lemma pull_keys {F : Func K}
    (φ : K →+* Fr K) (x y : Fr K)
    (hx : ∀ i, φ (D.x i) = base (D.x i) + x) (hu : ∀ i, φ (D.u i) = base (D.u i) + y)
    (r t k l : ℕ) (hkey : ∀ r' ≤ r, ∀ t' ≤ t, ∀ k' ≤ k, ∀ l' ≤ l,
      keySum D b c F r' t' k' l' = 0) :
    ∑ i : Ix a d, base (ku D b c i) * base (D.u i.2.1)^r * base (D.u i.2.2.2)^t *
      base (D.x i.1)^k * base (D.x i.2.2.1)^l *
      φ (F (D.u i.2.1) (D.x i.1) (D.u i.2.2.2) (D.x i.2.2.1)) = 0 := by
  let z (i : Ix a d) := base (ku D b c i) * φ (F (D.u i.2.1) (D.x i.1) (D.u i.2.2.2) (D.x i.2.2.1))
  have h' := lower_all (T:=Ix a d) (p:=r) (q:=t) (r:=k) (s:=l)
    (fun i => base (D.u i.2.1)) (fun i => base (D.u i.2.2.2))
    (fun i => base (D.x i.1)) (fun i => base (D.x i.2.2.1)) z y x
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h' ?_)
  · unfold z; ring
  intro r' hr t' ht k' hk l' hl
  have e := congrArg φ (hkey _ hr _ ht _ hk _ hl)
  simp only [keySum,map_sum,map_mul,map_pow,map_zero,ku_shift D b c _ φ base x y hx hu,hx,hu] at e
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) e
  unfold z; ring

lemma keySum_quad [CharP K 2] (W : Func K) (r t k l : ℕ) :
    keySum D b c W r t k l =
    D.quad (lift D.matrix (root b c)) (fun u s v y => (u+v)*(s+y)*W u s v y*u^r*v^t*s^k*y^l) := by
  simp only [keySum,Ix,Fintype.sum_prod_type,ku,Data.quad,LinearMap.coe_mk,AddHom.coe_mk,
    CharTwo.sub_eq_add]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

def sample (W : Func K) (i : Ix a d) :=
  W (D.u i.2.1) (D.x i.1) (D.u i.2.2.2) (D.x i.2.2.1)

def mult (r t k l : ℕ) (i : Ix a d) :=
  ku D b c i * (D.u i.2.1)^r * (D.u i.2.2.2)^t * (D.x i.1)^k * (D.x i.2.2.1)^l
lemma pull_coeff {F G : Func K} (φ : K →+* Fr K) (x y : Fr K)
    (hx : ∀ i, φ (D.x i) = base (D.x i) + x) (hu : ∀ i, φ (D.u i) = base (D.u i) + y)
    (P : Ix a d → K[X]) (N : ℕ) (scale : Fr K)
    (ev : ∀ i, sample D G i = (P i).coeff N)
    (he : ∀ i, inc (P i) = scale * φ (sample D F i))
    (r t k l : ℕ) (hkey : ∀ r' ≤ r, ∀ t' ≤ t, ∀ k' ≤ k, ∀ l' ≤ l,
      keySum D b c F r' t' k' l' = 0) : keySum D b c G r t k l = 0 := by
  have pull := pull_keys D b c φ x y hx hu r t k l hkey
  have poly : ∑ i, C (mult D b c r t k l i) * P i = 0 := by
    apply inc_inj
    rw [map_sum,map_zero,← mul_zero scale,← pull,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,he]
    change base (mult _ _ _ _ _ _ _ _) * _ = _
    simp only [mult,map_mul,map_pow,sample]
    ring
  have z := congrArg (fun p : K[X] => p.coeff N) poly
  simp only [finsetSum_coeff,coeff_C_mul,coeff_zero] at z
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) z
  exact congrArg (fun x => mult D b c r t k l i * x) (ev i)


#print axioms pull_coeff
end
end Harborth.EvenStage.Eight.Odd
