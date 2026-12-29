import PencilSpectralMoments
namespace Harborth.BasePaper.Pencil.Spectrum
open Harborth.Upper Harborth.Ribbon
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a b c : ℕ}
  {L : Labels K a b c} {y : E a b c → K}

lemma testA (hy : Test L y) (i)
    (ha : ∀ j, y (starA i (.inl (up j))) = 0)
    (hb : ∀ k, y (starA i (.inr (lo k))) = 0) (p) : y (starA i p) = 0 := by
  let z := fun p => μ L (starA i p) * y (starA i p)
  suffices z p = 0 from (mul_eq_zero.mp this).resolve_left (μ_ne L _)
  refine moment_star (y:=z) (injA L i) ?_ (fun j => by simp [z,ha]) (fun k => by simp [z,hb]) p
  intro d
  let u : Mon a b c := ⟨(d,⟨c-d.val,by omega⟩),by simp; omega⟩
  apply mul_left_cancel₀ (pow_ne_zero (s u) (L.ns i))
  rw [mul_zero,Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl (fun q _ => ?_)) ((stars (hy u)).1 i)
  rw [atA]
  change _ = z q * (L.s i ^ s u * _ ^ d.val)
  ring

lemma testB (hy : Test L y) (j)
    (ha : ∀ i, y (starB j (.inl (up i))) = 0)
    (hb : ∀ k, y (starB j (.inr (lo k))) = 0) (p) : y (starB j p) = 0 := by
  let z := fun p => μ L (starB j p) * y (starB j p)
  suffices z p = 0 from (mul_eq_zero.mp this).resolve_left (μ_ne L _)
  refine moment_star (y:=z) (injB L j) ?_ (fun i => by simp [z,ha]) (fun k => by simp [z,hb]) p
  intro d
  let u : Mon a b c := ⟨(⟨c-d.val,by omega⟩,d),by simp; omega⟩
  apply mul_left_cancel₀ (pow_ne_zero (r u) (L.nt j))
  rw [mul_zero,Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl (fun q _ => ?_)) ((stars (hy u)).2.1 j)
  rw [atB]
  change _ = z q * (L.t j ^ r u * _ ^ d.val)
  ring

lemma testC (hy : Test L y) (k)
    (ha : ∀ i, y (starC k (.inl (up i))) = 0)
    (hb : ∀ j, y (starC k (.inr (lo j))) = 0) (p) : y (starC k p) = 0 := by
  let z := fun p => μ L (starC k p) * y (starC k p) * nodeC L k p ^ c
  have np : nodeC L k p ≠ 0 := by
    cases p with
    | inl i => exact div_ne_zero (L.ns i) (L.nw k)
    | inr j => exact L.nt j
  suffices hz : z p = 0 from (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
    (pow_ne_zero c np))).resolve_left (μ_ne L _)
  refine moment_star (y:=z) (injC L k) ?_ (fun i => by simp [z,ha]) (fun j => by simp [z,hb]) p
  intro d
  let u : Mon a b c := ⟨(⟨min (b+c) (d.val+c),by omega⟩,⟨d.val-b,by omega⟩),by simp; omega⟩
  have eq : r u + s u = c+d.val := by simp [r,s,u]; omega
  apply mul_left_cancel₀ (pow_ne_zero (s u) (L.nw k))
  rw [mul_zero,Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl (fun q _ => ?_)) ((stars (hy u)).2.2 k)
  rw [atC,eq,pow_add]
  unfold z; ring

abbrev Pivot (a b c : ℕ) :=
  (Fin (a+1) × Fin (b+1)) ⊕ (Fin (a+1) × Fin c) ⊕ (Fin b × Fin c)

def key : Pivot a b c → E a b c
  | .inl (i,j) => .inl (up i,up j)
  | .inr (.inl (i,k)) => .inr (.inr (lo k,up i))
  | .inr (.inr (j,k)) => .inr (.inl (lo j,lo k))

lemma card (a b c : ℕ) : Fintype.card (Pivot a b c) = h a b c := by
  simp [Pivot,h]; ring

lemma determine (hy : Test L y) (hz : ∀ q, y (key q) = 0) : y = 0 := by
  have A i := testA hy (up i) (fun j => hz (.inl (i,j))) (fun k => hz (.inr (.inl (i,k))))
  have B j := testB hy (lo j) (fun i => A i (.inl (lo j))) (fun k => hz (.inr (.inr (j,k))))
  have C k := testC hy k (fun i => A i (.inr k)) (fun j => B j (.inr k))
  have B' j := testB hy j (fun i => A i (.inl j)) (fun k => C (lo k) (.inr j))
  funext e
  rcases e with ⟨i,j⟩ | (⟨j,k⟩|⟨k,i⟩)
  · exact B' j (.inl i)
  · exact B' j (.inr k)
  · exact C k (.inl i)

#print axioms determine
end
end Harborth.BasePaper.Pencil.Spectrum
