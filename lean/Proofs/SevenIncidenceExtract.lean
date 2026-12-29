import SevenIncidenceCap
import SevenMoment
import SevenFirstStrip
import SpokeExtractMain

/-! K567 §5. The same coefficient tensor has the sharpened leading
degree bound, all odd keys and the seven-row terminal moments. -/
namespace Harborth.BasePaper.Spoke.Seven
open Harborth.ParallelSmallOdd Harborth.ResidueDouble Finset Polynomial Coupled Extract NoPole
open Harborth.EvenStage Pencil
noncomputable section
variable {K : Type} [Field K] {d h n m : ℕ}
set_option maxHeartbeats 1800000

lemma polynomial_top (T : Coeff K 3 d 2) (v : K) : Deg d (fun u => topH T u v) := by
  apply Deg.sum
  intro z
  apply Deg.scale
  unfold topTerm
  have e := support z
  apply Deg.sub
  · split
    · exact ⟨X^z.val.1.1.val*C (v^z.val.2.1.val),
        (natDegree_mul_C_le _ _).trans (by rw [natDegree_X_pow];omega), by simp⟩
    · exact ⟨0,by simp,by simp⟩
  · split
    · exact ⟨X^z.val.2.1.val*C (v^z.val.1.1.val),
        (natDegree_mul_C_le _ _).trans (by rw [natDegree_X_pow];omega), by simp⟩
    · exact ⟨0,by simp,by simp⟩

lemma sharp [Infinite K] (T : Coeff K 3 d 2) (v : K)
    (e : Deg (d-2) (fun u => (u+v)*topH T u v)) : Deg (d-3) (fun u => topH T u v) := by
  obtain ⟨P,_,ep⟩ := polynomial_top T v
  obtain ⟨Q,hq,eq⟩ := e
  have id : Q = (X+C v)*P := by apply Polynomial.funext; intro u; simp [ep,eq]
  refine ⟨P,?_,ep⟩
  by_cases z : P = 0
  · simp [z]
  rw [id,natDegree_mul (X_add_C_ne_zero _) z,natDegree_X_add_C] at hq
  omega

variable {G : Grid K 7 (2*d)} {D : TripArc.Stars 7 (2*d) (2*h+1)}
    {F : PolyMat K 3 d h} {z : Fin (2*h+1) → K}

lemma active (data : Spoke.Data G D F m n 2) : Active 2 (U F n) := by
  intro p q e
  obtain ⟨hp,hq⟩ := data.high.support p q e
  have := data.ord.support data.strict e
  have := data.strict
  exact ⟨hp,hq,by omega⟩

variable [CharP K 2]

lemma lower (hd : 0 < d) (ht : ∀ j, G.t j ≠ 0) (data : Spoke.Data G D F m n 2) : 5 ≤ d := by
  by_contra! small
  obtain ⟨left,right,row,diag⟩ := incidence_raw hd ht (active data) data.inc
  obtain ⟨r,i,j,ne⟩ := data.ne
  rw [sample_raw (active data) ht] at ne
  exact ne (low hd (by omega) left right row diag _ _)

theorem extract [Infinite K] (hd : 5 ≤ d)
    (data : Spoke.Data G D F m n 2) (sy : ∀ p q, F p q = F q p) (van : Vanish G z D F)
    (hs : ∀ i, G.s i ≠ 0) (ht : ∀ j, G.t j ≠ 0) (ind : Tri.Independent G.s)
    (φ : K →+* Fr K) (fs : ∀ i, φ (G.s i) = (δ K * cst K (G.s i))⁻¹)
    (ft : ∀ j, φ (G.t j) = cst K (G.t j)) (r : Fin 7) (t : Fin (2*d)) :
    ∃ T : Coeff K 3 d 2, T ≠ 0 ∧
    T ∈ ((evenData D G.s G.t G.hs G.ht).along (root r t)).space 3 d 2 1 ∧
    (∀ v, Deg (d-3) (fun u => topH T u v)) ∧
    SevenMoment.Moments G.s G.t (SevenMoment.ribbon D K) r (topH T) := by
  obtain ⟨T,nz,mem,c,B,_,_,act',_,red,initial⟩ := pole data sy van hs ht ind φ fs ft r t
  have act := active data
  have eq := top_eq initial (strip_top T)
  refine ⟨T,nz,mem,fun v => sharp T v ?_,?_⟩
  · exact (top_cap hd hs ht fs ft act act' data.inc red v).eq fun u => eq u v
  · refine SevenMoment.sevenmoment (U:=U F n) (z:=c) fs ft hs ?_ D data.full ?_ r t
    · intro i j k
      rw [sample_raw act ht,← eq]
      exact top_red act red (ft j) (ft k)
    · intro i j k
      rw [sample_raw act ht]
      exact (incidence_raw (by omega) ht act data.inc).2.2.1 _ _

#print axioms lower
#print axioms extract
end
end Harborth.BasePaper.Spoke.Seven
