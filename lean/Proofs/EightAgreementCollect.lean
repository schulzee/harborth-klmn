import EightAgreementMass
import EightLocal
namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {m n : ℕ}
set_option maxHeartbeats 2400000

def On (u : Ix → K) (M : Mask) (Q : Fin 2 → K) (O : Finset Ix) : Prop :=
  ∃ a b : Ix → Bool, ∀ i j, i ≠ j → j ∉ O → Q 0 + u i * Q 1 ≠ 0 →
    M i j = (a i ^^ b j)

variable {u : Ix → K} {M : Mask} {Q : Fin 2 → K} {O T : Finset Ix}

lemma On.mono (h : On u M Q O) (le : O ⊆ T) : On u M Q T := by
  obtain ⟨a,b,e⟩ := h
  exact ⟨a,b,fun i j ij hj => e i j ij (mt (@le j) hj)⟩

lemma on_gauge (h : Gauge M ∅ O) : On u M Q O := by
  obtain ⟨a,b,e⟩ := h
  exact ⟨a,b,fun i j ij hj _ => e i j ij (notMem_empty _) hj⟩

lemma on_zero (h : Q = 0) : On u M Q O := by
  refine ⟨fun _ => false,fun _ => false,?_⟩
  intro i j _ _ e
  exact (e (by simp [h])).elim

lemma on_source {k : Ix} (h : Gauge M {k} O) (z : Q 0 + u k * Q 1 = 0) :
    On u M Q O := by
  obtain ⟨a,b,e⟩ := h
  refine ⟨a,b,fun i j ij hj ne => e i j ij ?_ hj⟩
  intro eq
  rw [mem_singleton.mp eq] at ne
  contradiction

def Covered {I : Type} (u : Ix → K) (B : I → Mask) (Q : I → Fin 2 → K) :=
  ∃ T : Finset Ix, T.card ≤ 5 ∧ ∀ a, On u (B a) (Q a) T

lemma agreement_of_covered (D : Data K (2*m+1) 8) (M : Row m → Mask)
    (P : Poly K m) (r : Row m)
    (h : Covered D.u (fun a => diff (M a) (M r)) (fun a => atY (coeff P) (D.x a))) :
    Agreement D M P := by
  obtain ⟨T,sz,H⟩ := h
  unfold On at H
  choose c b e using H
  refine ⟨T,sz,M r,fun i a => c a i,b,?_⟩
  intro a i j ij hj ne
  rw [value_coeff] at ne
  have z := e a i j ij hj ne
  have bit (a b c d : Bool) (e : (a ^^ b) = (c ^^ d)) : a = (b ^^ c ^^ d) := by decide +revert
  exact bit (M a i j) (M r i j) (c a i) (b a j) z

variable [CharP K 2] [Algebra (ZMod 2) K] {I : Type} (ind : AlgebraicIndependent (ZMod 2) u)
include ind
lemma pay_one (ho : O.card ≤ 1) (h : Kernel u M O Q) : ∃ j, On u M Q (insert j O) := by
  by_cases nz : Q = 0
  · exact ⟨0,on_zero nz⟩
  rcases local_root u ind (fun _ : Unit => M) O ho Q nz (fun _ => h) with
    ⟨i,z,g⟩|⟨j,g⟩
  · exact ⟨i,(on_source (g ()) z).mono (subset_insert _ _)⟩
  exact ⟨j,on_gauge (g ())⟩

lemma collect (B : I → Mask) (Q : I → Fin 2 → K) (S : Finset I) (ho : O.card ≤ 1)
    (sz : S.card + O.card ≤ 5) (ker : ∀ a ∈ S, Kernel u (B a) O (Q a))
    (good : ∀ a ∉ S, On u (B a) (Q a) O) : Covered u B Q := by
  choose j hj using fun a : S => pay_one ind ho (ker a a.property)
  refine ⟨univ.image j ∪ O,?_,?_⟩
  · have le : (univ.image j).card ≤ S.card := by simpa using (card_image_le (s:=univ) (f:=j))
    exact (card_union_le _ _).trans (by omega)
  intro a
  by_cases ha : a ∈ S
  · apply (hj ⟨a,ha⟩).mono
    exact insert_subset (mem_union_left _ (mem_image_of_mem j (mem_univ _))) subset_union_right
  exact (good a ha).mono subset_union_right

lemma stack (B : I → Mask) (Q : I → Fin 2 → K) (S : Finset I)
    (ker : ∀ a, Kernel u (B a) ∅ (Q a)) (good : ∀ a ∉ S, On u (B a) (Q a) ∅)
    {v : Fin 2 → K} (ne : v ≠ 0) (all : ∀ a ∈ S, Kernel u (B a) ∅ v) :
    Covered u B Q := by
  rcases local_array u ind (fun a : S => B a) ∅ (by simp) v ne
      (fun a => all a a.property) with ⟨i,g⟩|⟨j,g⟩
  · refine ⟨∅,by simp,?_⟩
    intro a
    by_cases h : a ∈ S
    · have x := g ⟨a,h⟩
      rcases kernel_root u ind (B a) ∅ (by simp) (Q a) (ker a) i x with z|z
      · exact on_source x z
      exact on_gauge z
    exact good a h
  refine ⟨insert j ∅,by simp,?_⟩
  intro a
  by_cases h : a ∈ S
  · exact on_gauge (g ⟨a,h⟩)
  exact (good a h).mono (empty_subset _)
end
end Harborth.EvenStage.Eight
