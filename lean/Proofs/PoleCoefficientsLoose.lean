import PoleCoefficientsProbe
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Finset
noncomputable section
variable {K : Type} [Field K] {a d i L : ℕ} (D : Data K (2*a+1) (2*d))
    {W : Func K}

def LeftCaps (a d L i f e g h : ℕ) :=
  f+g+i+2 ≤ 2*d ∧ e+h+2 ≤ 2*a ∧ f+h+i+3 ≤ a+d ∧ e ≤ a ∧ h ≤ a ∧ f+i < d+L
def Loose (a d L i : ℕ) : Submodule K (Func K) :=
  Submodule.span K {W | ∃ p q : Index a d, LeftCaps a d L i p.1 p.2 q.1 q.2 ∧ W = mon p q}

lemma loose_mono {f e g h : ℕ} (t : LeftCaps a d L i f e g h) :
    mono f e g h ∈ Loose (K:=K) a d L i := by
  unfold LeftCaps at t
  exact Submodule.subset_span
    ⟨(⟨f,by omega⟩,⟨e,by omega⟩),(⟨g,by omega⟩,⟨h,by omega⟩),t,rfl⟩

lemma reconstruct (w : W ∈ Loose a d L i) :
    W = ∑ p, ∑ q, probe D p q W • mon p q := by
  induction w using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨p,q,_,rfl⟩ := h
    simp [probe_mon,ite_and,ite_smul]
  | zero => simp
  | add _ _ _ _ h k =>
    simp only [map_add,add_smul,sum_add_distrib]
    exact congrArg₂ (· + ·) h k
  | smul c _ _ h =>
    simp only [map_smul,smul_eq_mul,mul_smul,← Finset.smul_sum]
    exact congrArg (c • ·) h

lemma probe_flip (w : W ∈ Loose a d L i) (p q : Index a d) :
    probe D p q (EvenStage.flip W) = probe D q p W := by
  induction w using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨b,c,_,rfl⟩ := h
    have eq : EvenStage.flip (mon b c) = (mon c b : Func K) := by
      funext u s v y
      change mon b c v y u s = _
      unfold mon mono; ring
    simp only [eq,probe_mon,and_comm]
  | zero => change probe D p q 0 = probe D q p 0; simp
  | add _ _ _ _ h k => rw [map_add,map_add,map_add,h,k]
  | smul _ _ _ h => rw [map_smul,map_smul,map_smul,h]

lemma probe_caps (w : W ∈ Loose a d L i) (p q : Index a d)
    (nz : probe D p q W ≠ 0) : LeftCaps a d L i p.1 p.2 q.1 q.2 := by
  by_contra bad
  apply nz
  suffices Loose (K:=K) a d L i ≤ LinearMap.ker (probe D p q) from this w
  apply Submodule.span_le.mpr
  rintro _ ⟨b,c,t,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,probe_mon,if_neg]
  rintro ⟨rfl,rfl⟩; contradiction

lemma full_caps (w : W ∈ Loose a d L i) (sy : EvenStage.flip W = W)
    (p q : Index a d) (nz : probe D p q W ≠ 0) : Allowed a d L i p.1 p.2 q.1 q.2 := by
  have h := probe_caps D w p q nz
  have k := probe_caps D w q p (by rw [← probe_flip D w,sy]; exact nz)
  unfold LeftCaps at h k; unfold Allowed Fits; omega

include D in
lemma symmetric_room (w : W ∈ Loose a d L i) (sy : EvenStage.flip W = W) :
    W ∈ Room a d i := by
  rw [reconstruct D w]
  refine Submodule.sum_mem _ (fun p _ => Submodule.sum_mem _ (fun q _ => ?_))
  by_cases h : probe D p q W = 0
  · simp [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,_,_,_,(full_caps D w sy p q h).1,rfl⟩)

end
end Harborth.PoleCoefficients
