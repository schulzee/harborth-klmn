import EvenStageSpoke

/-! Return from the projective field to the rational field of the two node lists. -/
namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Harborth.Paper2 Harborth.BasePaper.Spoke
noncomputable section

theorem bot_of_extend {K L : Type} [Field K] [Field L] [Algebra K L] {a d m n k b : ℕ}
    (D : Data K m n) (z : (D.extend L).space a d k b = ⊥) :
    D.space a d k b = ⊥ := by
  apply eq_bot_iff.mpr
  intro J hj
  have h : (fun i => algebraMap K L (J i)) ∈ (D.extend L).space a d k b := by
    constructor
    · intro r i s j hr hi e
      have g := congrArg (algebraMap K L) (hj.1 r i s j hr hi e)
      simpa only [Data.extend,Function.comp_apply,eval,alt,term,map_sum,map_mul,map_pow,
        map_sub,map_zero] using g
    · intro c hc r t u v hr ht hu hv
      have g := congrArg (algebraMap K L) (hj.2 c hc r t u v hr ht hu hv)
      simpa only [Data.extend,Function.comp_apply,Data.key,moment,Data.strip,lagrangeWeight,
        eval,alt,term,map_sum,map_mul,map_pow,map_sub,map_zero,map_inv₀,map_prod] using g
  rw [z,Submodule.mem_bot] at h
  change J = 0
  funext i
  apply (algebraMap K L).injective
  rw [Pi.zero_apply,map_zero]
  exact congrFun h i

variable {m : ℕ}
set_option maxHeartbeats 1200000 in
theorem transfer (D : Data (Joint (2*m+1) 8) (2*m+1) 8)
    (hx : D.x = rows _ _) (hu : D.u = cols _ _)
    (ho : orthogonal (binary D.bit)) (adj : Adjacency (binary D.bit))
    {P : Pairing (Joint (2*m+1) 8) (2*m+1) 8} (hp : Path P)
    (z : ∀ E : Data (Base m 4 0) (2*m+1) 8, E.x = (grid m 4 0).s →
      E.u = (grid m 4 0).t → orthogonal (binary E.bit) → Adjacency (binary E.bit) →
      ∀ Q, Path Q → (E.along Q).space m 4 2 1 = ⊥) :
    (D.along P).space m 4 2 1 = ⊥ := by
  let := charP_genField_zmod2 (2*m+1+8)
  obtain ⟨φ,hr,hc⟩ := survivor_field (a:=m) (d:=4) (h:=0) id Function.injective_id
  let := φ.toAlgebra
  let r : Fin (2*m+1) := ⟨0,by omega⟩
  let t : Fin 8 := 0
  have eq : (D.along P).space m 4 2 1 = (D.along (root r t)).space m 4 2 1 :=
    Data.space_path (d:=4) 1 D (weighted D ho r t) hp (path_root r t)
  rw [eq]
  apply bot_of_extend (L:=Base m 4 0)
  rw [← Data.extend_root]
  refine z (D.extend (Base m 4 0)) ?_ ?_ ho adj (root r t) (path_root r t)
  · funext i
    change φ (D.x i) = _
    rw [hx]
    exact hr i
  · funext i
    change φ (D.u i) = _
    rw [hu]
    exact hc i

#print axioms transfer
end
end Harborth.EvenStage.Eight
