import SpokeTransferField
import SpokeTransferClear

/-! Condition I is unchanged by the formal slope deformation. The reverse
implication pulls back a kernel element, without evaluating any rational
function at a pole. -/
namespace Harborth.BasePaper.Pencil
open Harborth.TripArc Polynomial
noncomputable section

variable {K F : Type} [Field K] [Field F] {l m n a b c : ℕ}
  (L : Nodes K l m n) (φ : K →+* F)

def mapSpokeNodes : Nodes F l m n where
  s := φ ∘ L.s
  t := φ ∘ L.t
  w := φ ∘ L.w
  hs := φ.injective.comp L.hs
  ht := φ.injective.comp L.ht
  hw := φ.injective.comp L.hw
  ns i := (map_ne_zero_iff _ φ.injective).mpr (L.ns i)
  nt j := (map_ne_zero_iff _ φ.injective).mpr (L.nt j)
  nw k := (map_ne_zero_iff _ φ.injective).mpr (L.nw k)
  triple i j k := by
    simp only [Function.comp_apply,← map_mul]
    exact φ.injective.ne (L.triple i j k)

theorem spoke_joint_iff (D : Stars l m n) :
    Joint (mapSpokeNodes L φ) D a b c ↔ Joint L D a b c := by
  have eq (e i) : row (mapSpokeNodes L φ) a b c e i = φ (row L a b c e i) := by
    rcases e with ⟨i,j⟩ | (⟨j,k⟩|⟨k,i⟩) <;>
      simp only [row,ev,point,mapSpokeNodes,Function.comp_apply,map_pow,map_mul,map_div₀]
  constructor
  · rw [joint_iff,joint_iff]
    intro ok f hf
    have z : φ ∘ f = 0 := by
      apply ok
      intro e d meet
      have v := congrArg φ (hf e d meet)
      have hollow_map (i j : Fin (h a b c)) :
          hollow F _ (φ ∘ f) i j = φ (hollow K _ f i j) := by
        simp only [hollow,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,Function.comp_apply]
        split_ifs <;> simp
      simpa only [atPair,pairing,hollow_map,eq,map_sum,map_mul,map_zero] using v
    funext i
    exact φ.injective ((congrFun z i).trans (map_zero φ).symm)
  · intro h
    let := φ.toAlgebra
    exact scalar_joint _ D L h eq

theorem spoke_charTwo (l m n : ℕ) : CharP (FractionRing (Field3 l m n)[X]) 2 := by
  obtain ⟨ψ,_⟩ := spoke_field_map l m n
  exact (RingHom.charP_iff_charP ψ 2).mp (charTwo l m n)

theorem lift_spoke {d h : ℕ} (D : Stars l m n) (bad : ¬ Joint (generic l m n) D a d h) :
    ∃ L : Nodes (FractionRing (Field3 l m n)[X]) l m n,
      (∀ i, L.s i = algebraMap (Field3 l m n)[X] _ (C ((generic l m n).s i))) ∧
      (∀ j, L.t j = algebraMap (Field3 l m n)[X] _ (C ((generic l m n).t j))) ∧
      (∀ k, L.w k = algebraMap (Field3 l m n)[X] _ (1 + X * C ((generic l m n).w k + 1))) ∧
      ¬ Joint L D a d h := by
  obtain ⟨ψ,hs,ht,hw⟩ := spoke_field_map l m n
  exact ⟨mapSpokeNodes (generic l m n) ψ,hs,ht,hw,fun h => bad ((spoke_joint_iff _ _ D).mp h)⟩

#print axioms spoke_joint_iff
#print axioms lift_spoke
#print axioms spoke_charTwo
end
end Harborth.BasePaper.Pencil
