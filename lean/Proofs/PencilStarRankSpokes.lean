import PencilStarRankFrame
namespace Harborth.BasePaper.Pencil.Star
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
variable {K I : Type} [Field K] [Fintype I] {p q : ℕ}

open Harborth.Upper
variable {l m n c C : ℕ} {v : V l m n} [CharP K 2]
    {L : Nodes K l m n} (D : TripArc.Stars l m n)

variable (L)
def frameA (i : Fin l) : Frame L (.inl i) (Fin m ⊕ Fin n) where
  edge := starA i
  inc := by rintro (j|k) <;> simp [starA,incident,ends]
  onto := by
    rintro (⟨a,b⟩|(⟨b,d⟩|⟨d,a⟩)) h <;> simp [incident,ends] at h
    · subst a; exact ⟨.inl b,rfl⟩
    · subst a; exact ⟨.inr d,rfl⟩
  inj := by
    have e : (fun r => arg L (.inl i) (starA i r)) = nodeA L i := by
      funext r; cases r <;> rfl
    rw [e]; exact injA L i
  size := by simp [degree]
  moments := by
    intro c C hn d hd
    have h := moment _ (injA L i) d (by simpa [degree] using hd)
    rw [← mul_zero (dA L i)⁻¹,← h,mul_sum]
    apply sum_congr rfl
    intro r _
    have e : arg L (.inl i) (starA i r) = nodeA L i r := by cases r <;> rfl
    simp [lambda,rho,e,wtA,mul_assoc]

def frameB (j : Fin m) : Frame L (.inr (.inl j)) (Fin l ⊕ Fin n) where
  edge := starB j
  inc := by rintro (i|k) <;> simp [starB,incident,ends]
  onto := by
    rintro (⟨a,b⟩|(⟨b,d⟩|⟨d,a⟩)) h <;> simp [incident,ends] at h
    · subst b; exact ⟨.inl a,rfl⟩
    · subst b; exact ⟨.inr d,rfl⟩
  inj := by
    have e : (fun r => arg L (.inr (.inl j)) (starB j r)) = nodeB L j := by
      funext r; cases r <;> rfl
    rw [e]; exact injB L j
  size := by simp [degree]
  moments := by
    intro c C hn d hd
    have h := moment _ (injB L j) d (by simpa [degree] using hd)
    rw [← mul_zero (dB L j)⁻¹,← h,mul_sum]
    apply sum_congr rfl
    intro r _
    have e : arg L (.inr (.inl j)) (starB j r) = nodeB L j r := by cases r <;> rfl
    simp [lambda,rho,e,wtB,mul_assoc]

def frameC (k : Fin n) : Frame L (.inr (.inr k)) (Fin l ⊕ Fin m) where
  edge := starC k
  inc := by rintro (i|j) <;> simp [starC,incident,ends]
  onto := by
    rintro (⟨a,b⟩|(⟨b,d⟩|⟨d,a⟩)) h <;> simp [incident,ends] at h
    · subst d; exact ⟨.inr b,rfl⟩
    · subst d; exact ⟨.inl a,rfl⟩
  inj := by
    have e : (fun r => arg L (.inr (.inr k)) (starC k r)) = nodeC L k := by
      funext r; cases r <;> rfl
    rw [e]; exact injC L k
  size := by simp [degree]
  moments := by
    intro c C hn d hd
    have h := moment _ (injC L k) d (by simpa [degree] using hd)
    rw [← mul_zero (dC L k)⁻¹,← h,mul_sum]
    apply sum_congr rfl
    intro r _
    have e : (point L (starC k r)).1 = nodeC L k r := by cases r <;> rfl
    simp only [lambda,rho,arg,e,mul_assoc,← pow_add]
    rw [show c + C+d = n-1+d by omega,pow_add,← mul_assoc,wtC,mul_assoc]

lemma hasFrame (v : V l m n) : ∃ (I : Type) (_ : Fintype I), Nonempty (Frame L v I) := by
  rcases v with i|(j|k)
  · exact ⟨_,_,⟨frameA L i⟩⟩
  · exact ⟨_,_,⟨frameB L j⟩⟩
  · exact ⟨_,_,⟨frameC L k⟩⟩

end
end Harborth.BasePaper.Pencil.Star
