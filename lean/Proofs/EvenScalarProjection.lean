import EvenScalarMoment
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] {a d i : ℕ}
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))
variable (ψ : Fin (2*d) → Fin (2*a) → Fin (2*d) → K)

def poly (a d : ℕ) (J : Coeff K) (u x v y : K) :=
  ∑ f : Fin (d+2), u^f.val * part a d J f x v y

def onCols (J : Coeff K) (p : ℕ) : Tri K := fun x v y =>
  ∑ j, lagrangeWeight G.u j * G.u j^p * poly a d J (G.u j) x v y

def onRows (J : Coeff K) (k : ℕ) : Tri K := fun u v y =>
  ∑ r, lagrangeWeight G.s r * G.s r^k * poly a d J u (G.s r) v y

/-- ℱ(J u^p v^q s^k Y^l) from the two path masks. -/
def functional (J : Coeff K) : Coeff K := fun p q k l =>
  G.mom φ (G.onCols J p) q k l +
    ∑ r, ∑ i, ∑ j, lagrangeWeight G.u i * lagrangeWeight G.s r * lagrangeWeight G.u j *
      ψ i r j * G.onRows J k (G.u i) (G.u j) (G.s r) *
      (G.u i^p * G.u j^q * G.s r^l)

theorem onCols_eq (J : Coeff K) (p : ℕ) : G.onCols J p = G.P₀ J p := by
  funext x v y
  simp only [onCols,poly,P₀,μ,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun j _ => by ring

theorem onRows_zero {J : Coeff K} (s : StageCaps a d i J) {k : ℕ} (hk : k+3 ≤ a+i) :
    G.onRows J k = 0 := by
  funext u v y
  simp only [onRows,poly,part,Finset.mul_sum,Pi.zero_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro f _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  by_cases z : J f j.1 j.2.1 j.2.2 = 0
  · simp [z,term]
  have := s _ _ _ _ z
  have sum := (Deg.power (K := K) (k+j.1.val)).mono (by omega : k+j.1.val ≤ 2*a-2)
  have eq := sum.sum G.hs G.row
  rw [← zero_mul (u^f.val * J f j.1 j.2.1 j.2.2 * v^j.2.1.val * y^j.2.2.val),
    ← eq,Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => by unfold term; ring

theorem projection {J : Coeff K} (s : StageCaps a d i J) (p q k l : ℕ) (hk : k+3 ≤ a+i) :
    G.functional φ ψ J p q k l = G.mom φ (G.P₀ J p) q k l := by
  simp [functional,G.onCols_eq,G.onRows_zero s hk]

theorem start_data (ha : 3 ≤ a) (hd : 3 ≤ d) {J : Coeff K}
    {Z : ℕ → ℕ → ℕ → K} (s : Supported a d J) (st : StageA a d (G.functional φ ψ J) Z)
    (keys : AllTiers a d (G.functional φ ψ J)) :
    G.FirstData φ J (G.functional φ ψ J) (G.P₀ J) Z := by
  refine ⟨s,st,?_,?_,G.P₀_below J,G.P₀_low hd J,G.P₀_high hd J⟩
  · intro c hc k hk l hl r hr m hm
    exact keys c hc r hr m (by omega) k hk l hl
  intro p _ q _ k hk l
  exact G.projection φ ψ s.start p q k l (by omega)

#print axioms projection
#print axioms start_data
end
end Harborth.EvenScalar.Grid
