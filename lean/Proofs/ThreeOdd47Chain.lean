import ThreeOdd47AllSizes
import ThreeOdd47Prepare

namespace Harborth.ThreeOdd47.Slot
open Harborth.TripArc Harborth.MainConjecture Harborth.Paper1
open Module LinearMap
noncomputable section
variable {a b : ℕ}

theorem direct_rank (G : B1 a b 1) {V : Type} [AddCommMonoid V] [Module (K a b) V]
    (E : V →ₗ[K a b] Values G)
    (inj : Function.Injective E) (iso : ∀ x y, pairing G (E x) (E y) = 0) :
    finrank (K a b) V ≤ (crossings G).card := by
  have bound := finrank_isotropic_le (pairing G) (nondegenerate G) (LinearMap.range E) (by
    rintro _ ⟨f,rfl⟩ _ ⟨g,rfl⟩
    exact iso f g)
  rw [finrank_prod,finrank_pi,Fintype.card_coe,← (LinearEquiv.ofInjective E inj).finrank_eq] at bound
  omega

theorem direct_bound (G : B1 a b 1) {W} (hw : Space G W) (z : ∀ f ∈ W, ordered G f = 0 → f = 0) :
    price G 0 ≤ excess G := by
  have inj : Function.Injective ((ordered G).comp W.subtype) := by
    intro f g h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply z _ (W.sub_mem f.property g.property)
    rw [map_sub,sub_eq_zero]
    exact h
  have bound := direct_rank (V:=↥W) G ((ordered G).comp W.subtype)
    inj (fun f g => hw.isotropic f f.property g g.property)
  rw [excess,le_sub_iff_add_le,add_comm]
  exact hw.size.trans (Int.ofNat_le.mpr bound)

theorem price_of_systems (space : SpaceGoal) (start : StartGoal) (tr : TransferGoal) : SPo := by
  apply single
  intro a b ha hb G
  obtain ⟨W,hw⟩ := space ha hb G
  obtain ⟨initial,next⟩ := start ha hb G
  apply direct_bound G hw
  have step : Closed G (Next G) := by
    intro f hf _ hz
    obtain ⟨S,hS,rfl⟩ := next f hf hz
    exact tr ha hb G S hS
  intro f hf hz
  obtain ⟨⟨S,hS,eq⟩,hs⟩ := initial W hw f hf hz
  have ent := tr ha hb G S hS
  rw [← eq] at ent
  have h := entry_zero G _ step _ ent
    (by rw [show rev (f + rev f) = rev f + rev (rev f) from
      map_add (MvPolynomial.rename flip) _ _,rev_rev,add_comm])
    (by rw [map_add,hz,ordered_rev G _ hz,add_zero])
  have hr := (CharTwo.add_eq_zero.mp h).symm
  obtain ⟨T,hT,e⟩ := hs hr
  have r := tr ha hb G T hT
  rw [← e] at r
  exact entry_zero G _ step _ r hr hz

theorem odd_of_systems (space : SpaceGoal) (start : StartGoal) (tr : TransferGoal)
    {l m n : ℕ} (hl : Odd l) (hm : Odd m) (hn : Odd n) :
    cr l m n = H l m n ∧ Upper.rectilinear l m n = H l m n :=
  all_of_price (price_of_systems space start tr) hl hm hn

#print axioms price_of_systems
#print axioms odd_of_systems
end
end Harborth.ThreeOdd47.Slot
