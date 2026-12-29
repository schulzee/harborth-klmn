import PoleCoefficientsHalf
/-! Both papers use the same column step once transport is available. -/
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d i L : ℕ}
    (D : Data K (2*a+1) (2*d))
    (T : Fin (2*d) → Tournament (Fin (2*a+1)))
    (Q : Fin (2*d) → BivPoly K (a-1) (a-1)) (W : Func K)

theorem stage (hd : 1 ≤ d) (ha : 1 ≤ a) (φ : GenField (2*a+1) (ZMod 2) →+* K)
    (hx : D.x = φ ∘ genNodes (2*a+1) (ZMod 2)) (axes : Axes D)
    (ord : Ordered D T) (quot : Quotient D Q W)
    (alt : W ∈ Alternating a d L i)
    (cross : ZeroCross D W) {P : Pairing K (2*a+1) (2*d)} (ho : orthogonal D.matrix)
    (adj : Adjacency D.matrix) (hp : Path P) (hl : D.lift = lift D.matrix P)
    (bin : ∀ p i q j, D.lift p i q j ^ 2 = D.lift p i q j)
    (key : ∃ N ∈ Room a d i, Half W N ∧ D.quad D.lift (halfKey W N) = 0)
    (test : Tests D W a) :
    (∀ j s y, W (D.u j) s (D.u j) y = 0) ∧
    (∀ p ≤ d, ∀ q < d, raw D p q (a-1) (a-1) W = 0) ∧
    ∀ V ∈ Alternating a d L (i+1), W = (fun u s v y => (u-v)*V u s v y) →
      Tests D V a ∧ ZeroCross D V ∧
      ∃ N ∈ Room a d (i+1), Half V N ∧ D.quad D.lift (halfKey V N) = 0 := by
  obtain ⟨N,hn,half,hN⟩ := key
  have sq := square_of_half D T Q W N ord quot half (alt_room alt) hn cross ho adj hp hl bin hN
  obtain ⟨z,edge⟩ := detector D T Q W ha φ hx axes sq test
  refine ⟨?_,edge,?_⟩
  · intro j s y; rw [quot j,z]; simp [evalBiv]
  intro V hv div
  refine ⟨inherit_tests D hp hl (alt_box hv) hd (by rwa [← div]),?_,next_half D hv div test edge⟩
  intro p j q k h g b
  have hz := cross p j q k h g b
  rw [div] at hz
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (D.hu.ne g))

#print axioms stage
end
end Harborth.PoleCoefficients
