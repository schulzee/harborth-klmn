import EvenStageTranslated
import EvenTranslate

/-! Card #202, Theorem A. The hypotheses on the binary matrix are
exactly the adjacency and cycle identities used in the proof. They are
weaker than (B1), since the diagonal bit is not prescribed. The path
system is arbitrary. The nodes are independent generators over 𝔽₂. -/
namespace Harborth.EvenStage
open Harborth.Paper1 Harborth.Paper2 Module OrderOne
noncomputable section
variable {K : Type} [Field K] {a d m n : ℕ}

lemma weighted_adj [CharP K 2] (D : Data K m n) (h : Adjacency (binary D.bit)) :
    Adjacency D.matrix := by
  let inst := ZMod.algebra K 2
  have eq : D.matrix = fun p i q j => algebraMap (ZMod 2) K (binary D.bit p i q j) := by
    funext p i q j
    simp only [Data.matrix,binary]
    split <;> simp
  rw [eq]
  intro p i q j
  rw [← map_sub,h p i q j,map_add]
  split_ifs <;> simp

theorem theorem_A (ha : 2 ≤ a) (hd : 2 ≤ d)
    (D : Data.Original a d) (hx : D.x = rows _ _) (hu : D.u = cols _ _)
    (ho : orthogonal (binary D.bit)) (adj : Adjacency (binary D.bit))
    {P : Pairing (Joint (2*a) (2*d)) (2*a) (2*d)} (hp : Path P) :
    (D.along P).space a d 1 0 = ⊥ := by
  let _ := charP_genField_zmod2 (2*a+2*d)
  let b : Fin (2*a) := ⟨0,by omega⟩
  let c : Fin (2*d) := ⟨0,by omega⟩
  have wm := weighted D ho b c
  have eq : (D.along P).space a d 1 0 = (D.along (root b c)).space a d 1 0 :=
    Data.space_path 0 D wm hp (path_root b c)
  rw [eq]
  apply eq_bot_iff.mpr
  intro J hJ
  change J = 0
  by_contra ne
  obtain ⟨Q,nz,mem⟩ := translation D hx hu b c hJ ne
  exact nz (translated_zero ha hd D hx hu b c wm (weighted_adj D adj) mem)

/-- Corollary D with the unconditional order-one bound from Theorem A. -/
theorem odd_order_one [CharP K 2] [Algebra (Joint (2*a) (2*d)) K]
    (ha : 2 ≤ a) (hd : 2 ≤ d)
    (D : Data K (2*a+1) (2*d)) (p : Fin (2*a+1)) (S : Data.Original a d)
    (hx : S.x = rows _ _) (hu : S.u = cols _ _) (emb : Data.Embedded (D.remove p) S)
    (ho : orthogonal (binary D.bit)) (adj : Adjacency (binary D.bit))
    {P : Pairing K (2*a+1) (2*d)} (hp : Path P) :
    (D.along P).space a d 1 1 = ⊥ := by
  let _ := charP_genField_zmod2 (2*a+2*d)
  let b : Fin (2*a) := ⟨0,by omega⟩
  let c : Fin (2*d) := ⟨0,by omega⟩
  have hs : orthogonal (binary S.bit) := by
    rw [← emb.bits]
    exact orth_restrict (B := binary D.bit) p ho
  have ad : Adjacency (binary S.bit) := by
    rw [← emb.bits]
    intro r i t j
    have h := adj (p.succAbove r) i (p.succAbove t) j
    simpa only [Fin.succAbove_right_injective.eq_iff]
      using! h
  have le := binary_deletion (by omega) (by omega) 1 D p S emb ho hp (path_root b c)
  rw [theorem_A ha hd S hx hu hs ad (path_root b c),finrank_bot] at le
  exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero le)

#print axioms theorem_A
#print axioms binary_deletion
#print axioms odd_order_one
end
end Harborth.EvenStage

