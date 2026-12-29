import SplitAllMomentBox
namespace Harborth.EvenStage.Cluster
open Harborth.EvenScalar Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] {N M A B C t : ℕ}
set_option maxHeartbeats 1600000

def br (G : Grid K N M) (φ : Mask K N M) (P : Harborth.EvenScalar.Tri K) (k m l : ℕ) :=
  G.H φ (fun x v y => (x+y) * P x v y * (x^k * v^m * y^l))

theorem root_square (G : Grid K N M) (φ : Mask K N M)
    {P : Harborth.EvenScalar.Tri K} (box : P ∈ RectSpace K A B C) {b h : ℕ}
    (first : ∀ k q l : ℕ, k ≤ A → q ≤ B+2*b → l ≤ C+2*h → br G φ (up K (t+t) P) k q l = 0) :
    G.H φ (fun x v y => (x+y) * (up K t P x v y * v^b * y^h)^2) = 0 := by
  let T : Harborth.EvenScalar.Tri K →ₗ[K] K := {
    toFun := fun U => G.H φ (fun s v y => (s+y)*up K (t+t) P s v y*U s v y*v^(2*b)*y^(2*h))
    map_add' := by intros; simp [H,mul_add,add_mul,Finset.sum_add_distrib]
    map_smul' := by
      intro r U
      simp only [H,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring }
  have le : RectSpace K A B C ≤ LinearMap.ker T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,g,t,he,hg,ht,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,← first e (g+2*b) (t+2*h)
      (by omega) (by omega) (by omega)]
    simp only [T,LinearMap.coe_mk,AddHom.coe_mk,br,up]
    congr 1; funext s v y; ring
  have h₀ : T P = 0 := le box
  rw [← h₀]
  simp only [T,LinearMap.coe_mk,AddHom.coe_mk,up,pow_add]
  congr 1; funext s v y; ring


lemma up_br (G : Grid K N M) (φ : Mask K N M) (P : Harborth.EvenScalar.Tri K) (k q l : ℕ) :
    br G φ (up K (t+t) P) k q l = br G φ (up K t P) (k+t) q l := by
  unfold br
  congr 1
  funext x v y
  simp only [up,LinearMap.coe_mk,AddHom.coe_mk,pow_add]
  ring

#print axioms root_square
end
end Harborth.EvenStage.Cluster
