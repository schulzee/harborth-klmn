import EvenScalarHorizontal
import EvenStageLast
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d p q k l : ℕ}
variable {G : Grid K (2*a) (2*d)} {φ : Mask K (2*a) (2*d)}

def horizontal (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d)) (D U : EvenScalar.Tri K) :=
  G.H φ (fun x v y => y * (D x v y ^ 2 + G.κ v * U x v y ^ 2))

def projected (G : Grid K (2*a) (2*d)) (D U : EvenScalar.Tri K) (p : ℕ) : EvenScalar.Tri K :=
  fun x v y => G.top p v (D x v y) (U x v y)

theorem diff_horizontal (bin : Binary φ) (A : Axis G.s G.u l k) (B : Axis G.u G.s p q)
    (hp : p ≤ d) (hq : q < d) (hk : k < a) (hl : l ≤ a) (D U : EvenScalar.Tri K) :
    A.E (A.D (B.E (B.D (G.horizontal φ D U)))) =
      (G.mom φ (G.projected D U p) q k l + G.mom φ (G.projected D U q) p k l)^2 := by
  simp only [horizontal,H,map_sum,mom,← Finset.sum_add_distrib,CharTwo.sum_sq]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [mixed B A hp hq hk hl r t j _ _ _ (bin r t j)]
  unfold projected
  congr 1
  ring

omit [CharP K 2] in
theorem axes (ind : G.Independent) (k l p q : ℕ) :
    Nonempty (Axis G.s G.u l k) ∧ Nonempty (Axis G.u G.s p q) := by
  obtain ⟨D,x,y⟩ := ind (fun r => lagWt G.s r * G.s r ^ (2*l)) (fun _ => 0)
  obtain ⟨E,h,t⟩ := ind (fun r => lagWt G.s r * G.s r ^ (2*k+1)) (fun _ => 0)
  obtain ⟨U,s,u⟩ := ind (fun _ => 0) (fun j => lagWt G.u j * G.u j ^ (2*p))
  obtain ⟨V,s',u'⟩ := ind (fun _ => 0) (fun j => lagWt G.u j * G.u j ^ (2*q+1))
  exact ⟨⟨D,E,x,h,y,t⟩,⟨U,V,u,u',s,s'⟩⟩

theorem stage_C (ind : G.Independent) (bin : Binary φ) (D U : EvenScalar.Tri K)
    (T : Fin (2*a) → Tournament (Fin (2*d))) (Q : Fin (2*a) → K → K → K)
    (sq : rawS G.s G.u (liftedRow T G.u Q) = G.horizontal φ D U) :
    G.StageC φ (G.projected D U) (EvenStage.Z T G.s G.u Q) := by
  intro p hp q hq k hk l hl
  obtain ⟨⟨A⟩,⟨B⟩⟩ := axes ind k l p q
  apply square_injective
  rw [← diff_horizontal bin A B hp hq hk hl,← sq,← rawZ_eq]
  simp only [rawS,rawZ,map_sum,CharTwo.sum_sq]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (factor G.s r r) (factor G.u i j),
    paired B A G.hu G.hs (by omega) (by omega) (by omega) (by omega)]
  unfold powerWeight
  rw [pow_add]; ring

omit [CharP K 2] in
theorem projected_one (G : Grid K (2*a) (2*d)) (hd : 3 ≤ d) (J : Coeff K)
    (p : ℕ) (hp : p ≤ d) :
    G.projected (part a d J d) (part a d J (d+1)) p = G.P₁ J p := by
  funext x v y
  rcases lt_trichotomy p (d-1) with lo|eq|hi
  · simp [P₁,lo,projected,top,α,show p ≠ d by omega,G.mu_zero (show d+p+2 ≤ 2*d by omega)]
  · subst p
    simp [P₁,projected,top,α,show d-1 ≠ d by omega,G.mu_top (show d+(d-1)+1 = 2*d by omega)]
  rw [show p = d by omega]
  simp [P₁,projected,top,α,dv,show ¬ d < d-1 by omega,show d ≠ d-1 by omega,show d+d = 2*d by omega,G.mu_next,
    add_comm G.τ]

omit [CharP K 2] in
theorem projected_two (G : Grid K (2*a) (2*d)) (J : Coeff K)
    (p : ℕ) (hp : p ≤ d) :
    G.projected (part a d J (d+1)) 0 p = P₂ a d J p := by
  funext x v y
  rcases hp.eq_or_lt with e|e
  · subst p; simp [projected,top,P₂]
  simp [projected,top,P₂,e,e.ne]

#print axioms stage_C
end
end Harborth.EvenScalar.Grid
