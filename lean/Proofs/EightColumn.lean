import EightColumnBase
namespace Harborth.EvenStage.Eight
open Harborth.PoleCoefficients Finset
noncomputable section
variable {K : Type} [Field K] {m : ℕ} {D : Data K (2*m+1) 8} {J : Arr K m}

def spanCap (m : ℕ) : Submodule K (Func K) :=
  Submodule.span K {W | ∃ f e g h, Cap m f g e h ∧ W = mono f e g h}

lemma Fits.span_mem (F : Fits D J) : eval J ∈ spanCap m := by
  apply F.pairs
  intro i j k l ne
  apply Submodule.add_mem
  · exact Submodule.subset_span ⟨_,_,_,_,F.cap i j k l ne,rfl⟩
  · exact Submodule.subset_span ⟨_,_,_,_,F.cap j i l k (by rwa [F.alt.1 j i l k]),rfl⟩

lemma prod_span {W N : Func K} (hW : W ∈ spanCap m) (hN : N ∈ spanCap m) :
    W * N ∈ Product m 4 := by
  induction hW using Submodule.span_induction with
  | mem M hm =>
    obtain ⟨f,e,g,h,hw,rfl⟩ := hm
    induction hN using Submodule.span_induction with
    | mem N hn =>
      obtain ⟨r,k,t,l,hn,rfl⟩ := hn
      unfold Cap at hw hn
      apply Submodule.subset_span
      refine ⟨f+r,e+k,g+t,h+l,by omega,by omega,by omega,by omega,?_⟩
      funext u s v y
      simp only [mono,Pi.mul_apply,pow_add]; ring
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ x y => rw [mul_add]; exact Submodule.add_mem _ x y
    | smul c _ _ x => rw [mul_smul_comm]; exact Submodule.smul_mem _ c x
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ x y => rw [add_mul]; exact Submodule.add_mem _ x y
  | smul c _ _ x => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c x


variable [CharP K 2]

lemma Fits.tiers (F : Fits D J) : Tiers (d:=4) D 2 (eval J) := by
  intro c hc p q k l a b e h
  refine Eq.trans ?_ (F.keys c hc p q k l a b e h)
  simp only [raw,LinearMap.comp_apply,LinearMap.mul_apply']
  congr 1
  funext u s v y
  simp only [Pi.mul_apply,mono,CharTwo.sub_eq_add]
  ring

set_option maxHeartbeats 1200000 in
lemma Fits.half (F : Fits D J) :
    ∃ N ∈ spanCap m, Half (eval J) N ∧ D.quad D.lift (PoleCoefficients.halfKey (eval J) N) = 0 := by
  let W := eval J
  have test (f e g h c : ℕ) (hc : c ≤ 2) (a : f+c < 4) (b : g < 4+c)
      (k : e+c ≤ m) (l : h ≤ m+c) : functional (d:=4) D W (mono f e g h) = 0 := by
    rw [functional_mono]
    exact F.tiers c hc f g e h a b k l
  let M := spanCap (K:=K) m ⊓ LinearMap.ker (functional (d:=4) D W)
  let S := LinearMap.id (R:=K) (M:=Func K) + EvenStage.flip
  have le : wide (K:=K) m ≤ M.map S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,e,g,h,hf,b,c,k,l,rfl⟩
    have hf' : Cap m g f h e := by
      unfold Cap at hf ⊢; omega
    have opt : functional (d:=4) D W (mono f e g h) = 0 ∨ functional (d:=4) D W (mono g h f e) = 0 := by
      unfold Cap at hf
      by_cases hu : max (f+m) (e+3) ≤ max (g+m) (h+3)
      · left; exact test f e g h (max (g-3) (h-m)) (by omega) (by omega) (by omega) (by omega) (by omega)
      · right; exact test g h f e (max (f-3) (e-m)) (by omega) (by omega) (by omega) (by omega) (by omega)
    rcases opt with x|x
    · refine ⟨mono f e g h,⟨Submodule.subset_span ⟨_,_,_,_,hf,rfl⟩,x⟩,?_⟩
      funext u s v y
      change mono f e g h u s v y + mono f e g h v y u s = _
      simp only [Pi.add_apply,mono]; ring
    · refine ⟨mono g h f e,⟨Submodule.subset_span ⟨_,_,_,_,hf',rfl⟩,x⟩,?_⟩
      funext u s v y
      change mono g h f e u s v y + mono g h f e v y u s = _
      simp only [Pi.add_apply,mono]; ring
  obtain ⟨N,⟨hn,hz⟩,he⟩ := le F.wide_mem
  refine ⟨N,hn,?_,hz⟩
  intro u s v y; rw [← he]; rfl

theorem Fits.col_trace (F : Fits D J) (ind : D.JointIndependent)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {P : Pairing K (2*m+1) 8} (hp : Path P) (hl : D.lift = lift D.matrix P)
    (bin : ∀ p i q j, D.lift p i q j ^ 2 = D.lift p i q j) :
    Data.ColumnTrace (n:=4) D adj (eval J) := by
  obtain ⟨N,n,h,key⟩ := F.half
  exact Column.trace_of_half (d:=4) D (eval J) N ind h (prod_span F.span_mem n)
    F.cross ho adj hp hl bin key

#print axioms Fits.col_trace
end
end Harborth.EvenStage.Eight
