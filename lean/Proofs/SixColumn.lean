import SixColumnSpace
import EvenStageExchange
import EvenStageAxis

/-!
# The six-column base, card 110, Theorem A2

On the original alternating coefficient space, the order-two crossing
and path equations have zero kernel. The B1 hypotheses are binary.
The proof permits arbitrary scalar extensions and arbitrary paths.
-/
namespace Harborth.SixColumn
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2
noncomputable section

abbrev FieldOf (n : ℕ) := GenField (n+6) (ZMod 2)
abbrev Mask (n : ℕ) := Fin n → Fin 6 → Fin n → Fin 6 → Bool

variable {n a : ℕ}

def source (R : Mask n) : Data (FieldOf n) n 6 where
  x := rows n 6
  u := cols n 6
  hx := (genNodes_injective _ (ZMod 2)).comp (Fin.castAdd_injective _ _)
  hu := (genNodes_injective _ (ZMod 2)).comp (Fin.natAdd_injective _ _)
  bit := R
  lift := 0

lemma source_independent (R : Mask n) : independent (nodes (source R)) := by
  intro v w
  obtain ⟨D,h⟩ := generic_velocity (n := n+6) (Fin.addCases v w)
  exact ⟨D,fun i => by simp [nodes,source,rows,h],fun i => by simp [nodes,source,cols,h]⟩

lemma source_symm (R : Mask n) (adj : Adjacency (binary R)) :
    ∀ r t i j, bits (source R) r t i j + bits (source R) t r j i =
      (if r=t then 1 else 0) + (if i=j then 1 else 0) := by
  intro r t i j
  let inst := ZMod.algebra (FieldOf n) 2
  have eq := congrArg (algebraMap (ZMod 2) (FieldOf n)) (adj r i t j)
  simpa only [binary,bits,source,map_sub,map_add,apply_ite (algebraMap (ZMod 2) (FieldOf n)),
    map_one,map_zero,CharTwo.sub_eq_add] using! eq

lemma root_zero (ha : 4 ≤ a) (R : Mask (2*a+1))
    (adj : Adjacency (binary R)) (ho : orthogonal (binary R)) :
    ((source R).along (root 0 0)).space a 3 2 1 = ⊥ := by
  have b1 : B1 ((source R).along (root 0 0)) := ⟨source_symm R adj,weighted (source R) ho 0 0⟩
  refine space_zero _ rfl ha (source_independent R) b1 (root 0 0) (path_root _ _) ?_ rfl
  intro r i t j
  simp only [root,Pi.add_apply,Pi.sub_apply,unit,CharTwo.sub_eq_add,CharTwo.add_sq]
  split_ifs <;> simp

/-- Theorem A2 for every a ≥ 4. The bit mask may be any abstract B1
pairing. Its diagonal is immaterial here. -/
theorem six_column_base (ha : 4 ≤ a) (R : Mask (2*a+1))
    (adj : Adjacency (binary R)) (ho : orthogonal (binary R))
    (E : Type) [Field E] [Algebra (FieldOf (2*a+1)) E]
    (P : Pairing E (2*a+1) 6) (hp : Path P) :
    (((source R).extend E).along P).space a 3 2 1 = ⊥ := by
  let inst : CharP E 2 := charP_of_injective_ringHom
    (algebraMap (FieldOf (2*a+1)) E).injective 2
  have h := weighted ((source R).extend E) ho 0 0
  have eq : (((source R).extend E).along P).space a 3 2 1 =
      (((source R).extend E).along (root 0 0)).space a 3 2 1 :=
    Data.space_path (a:=a) (d:=3) 1 _ h hp (path_root _ _)
  rw [eq,Data.extend_root]
  have le := Data.extend_dim ((source R).along (root 0 0)) E a 3 2 1
  rw [root_zero ha R adj ho] at le
  apply Submodule.finrank_eq_zero.mp; apply Nat.eq_zero_of_le_zero; simpa using le

#print axioms six_column_base
end
end Harborth.SixColumn
