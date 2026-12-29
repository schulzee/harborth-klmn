import EvenStageResidues
namespace Harborth.EvenStage.General
open Harborth.EvenScalar Harborth.EvenScalar.Grid Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] {a d t L : ℕ}
variable (G : Grid K (2*a) (2*d)) (φ : EvenScalar.Mask K (2*a) (2*d))
    (ψ : EvenScalar.Mask K (2*d) (2*a)) (J : Expansion4 K a d L)
set_option maxHeartbeats 1500000

def transposed : Grid K (2*d) (2*a) := ⟨G.u,G.s,G.hu,G.hs,G.col,G.row⟩

def first (r : ℕ) : EvenScalar.Tri K := fun s v y =>
  ∑ i, lagrangeWeight G.u i * (G.u i+v) * G.u i^r * J.eval (G.u i) s v y

lemma first_expansion (r : ℕ) (s v y : K) :
    first G J r s v y = ∑ f : Fin (d+L),
      (G.μ (r+f.val+1) + v*G.μ (r+f.val)) * J.strip f s v y := by
  simp only [first,J.decompose,μ,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun i _ => by ring

lemma horizontal_project (r m k l : ℕ) :
    G.bracket φ (first G J r) k m l = horizontal G φ L J.strip r m k l := by
  unfold bracket
  simp only [first_expansion,Finset.mul_sum,Finset.sum_mul]
  rw [H_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [bracket,H,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun i _ => by ring

lemma permute {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → ι → κ → κ → K) :
    (∑ j, ∑ i, ∑ c, ∑ b, f j i c b) = ∑ b, ∑ c, ∑ i, ∑ j, f j i c b := by
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

def key (r m k l : ℕ) :=
  let F := OrderOne.tests G.s G.u φ (fun i c j => ψ i j c) J.eval
  gap F k l (r+1) m + gap F k l r (m+1)

lemma split_key (r m k l : ℕ) :
    key G φ ψ J r m k l =
      horizontal G φ L J.strip r m k l +
        (transposed G).bracket ψ (J.Q (transposed G) k) r l m := by
  rw [← horizontal_project]
  simp only [key,gap,OrderOne.tests,rawF,OrderOne.lifted,powerWeight,
    lagWt_eq_lagrangeWeight,bracket,H,wt,first,Expansion4.project,
    transposed,Finset.sum_mul,Finset.mul_sum]
  conv_rhs =>
    lhs
    rw [Finset.sum_comm]
    arg 2; ext b; arg 2; ext c; rw [Finset.sum_comm]
  conv_rhs => rhs; rw [permute]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def NormalKeys :=
  ∀ r m k l, r ≤ d+L → k ≤ a+L → m < d+L → l < a+L →
    r+m+2 ≤ 2*d → k+l+2 ≤ 2*a → r+l+2 ≤ a+d → k+m+2 ≤ a+d →
    key G φ ψ J r m k l = 0

theorem initial_tests [CharP K 2] (ha : L < a) (hd : L < d) (ind : G.Independent)
    (bin : Binary ψ) (sep : Separates G φ L) (keys : NormalKeys G φ ψ J) :
    AllU G φ L J.strip ∧ ∀ t, 1 ≤ t → t ≤ depth L d →
      FullBox (transposed G) ψ t (J.Q (transposed G) (a-1-t)) := by
  have independent : (transposed G).Independent := by
    intro v w
    obtain ⟨A,h,g⟩ := ind w v
    exact ⟨A,g,h⟩
  refine initial_both G φ _ ψ _ _ ha hd sep ?_ (J.low _) independent bin
    (fun _ => J.bound _ ha)
  intro r m k l er ek em el rm kl rl km
  rw [← split_key]
  exact keys _ _ _ _ er ek em el rm kl rl km

#print axioms initial_tests
end
end Harborth.EvenStage.General

