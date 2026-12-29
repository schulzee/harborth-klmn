import Even47Index
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support Limits
noncomputable section
variable {a d : ℕ} {D : B1 a d}

def bandCoef (ha : 0 < a) (f : Strips D) : Bands a d → K a d
  | ⟨c,.inl (m,b,h)⟩ => dc ha (f c).1 m b.val h.val
  | ⟨c,.inr (h,b,m)⟩ => br ha (f c).2 h b.val m.val

def idxCoef (ha : 0 < a) (f : Domain D) : Index a d → K a d :=
  Sum.elim f.1 (Sum.elim (bandCoef ha f.2.1) (bandCoef ha f.2.2))

theorem sum_band (ha : 0 < a) (f : Strips D) :
    (∑ i : Bands a d, bandCoef ha f i • mono (bandPow i)) = halfSlot ha f := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro c _
  rw [Fintype.sum_sum_type]
  apply congrArg₂ (· + ·) <;> funext i p q r <;>
    simp only [Fintype.sum_prod_type,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      bandCoef,bandPow,mono,highC,highR,colVal,rowVal,mul_sum] <;>
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem sum_idx (ha : 0 < a) (f : Domain D) :
    (∑ i : Index a d, idxCoef ha f i • mono (idxPow i)) = polynomial ha f := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  unfold polynomial
  apply congrArg₂ (· + ·)
  · rfl
  apply congrArg₂ (· + ·)
  · exact sum_band ha f.2.1
  change _ = flipMap a d (halfSlot ha f.2.2)
  rw [← sum_band,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul]
  exact congrArg (fun v : Slot a d => bandCoef ha f.2.2 i • v) (rev_mono (bandPow i)).symm

theorem recover_index (ha : 0 < a) (f : Domain D) (i : Index a d) :
    decode a d (idxPow i) (polynomial ha f) = idxCoef ha f i := by
  classical
  rw [← sum_idx,map_sum,sum_eq_single_of_mem i (mem_univ i)]
  · rw [map_smul,decode_mono _ _ ⟨_,tagged i⟩,if_pos rfl,smul_eq_mul,mul_one]
  intro j _ h
  rw [map_smul,decode_mono _ _ ⟨_,tagged j⟩,if_neg (fun e => h (idx_inj e.symm)),smul_zero]

#print axioms recover_index
end
end Harborth.Even47.Ordered
