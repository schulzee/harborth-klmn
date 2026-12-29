import TenColumnBase
namespace Harborth.EvenStage.Ten
open Harborth.PoleCoefficients Finset
noncomputable section
variable {K : Type} [Field K] {D : Data K 9 10} {J : Arr K}

def spanCap : Submodule K (Func K) :=
  Submodule.span K {W | ∃ f e g h, Cap f g e h ∧ W = mono f e g h}

lemma Basic.span_mem (F : Basic D J) : eval J ∈ spanCap := by
  apply F.pairs
  intro i j k l ne
  apply Submodule.add_mem
  · exact Submodule.subset_span ⟨_,_,_,_,F.cap i j k l ne,rfl⟩
  · exact Submodule.subset_span ⟨_,_,_,_,F.cap j i l k (by rwa [F.alt.1 j i l k]),rfl⟩

lemma prod_span {W N : Func K} (hW : W ∈ spanCap) (hN : N ∈ spanCap) :
    W * N ∈ Product 4 5 := by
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

lemma Fits.tiers (F : Fits D J) : Tiers (a:=4) (d:=5) D 2 (eval J) := by
  intro c hc p q k l a b e h
  refine Eq.trans ?_ (F.keys c hc p q k l a b e h)
  simp only [raw,LinearMap.comp_apply,LinearMap.mul_apply']
  congr 1
  funext u s v y
  simp only [Pi.mul_apply,mono,CharTwo.sub_eq_add]
  ring

set_option maxHeartbeats 1200000 in
lemma Fits.key (F : Fits D J) : Key D J := by
  intro i j k l ne
  have h := F.cap i j k l ne
  unfold Cap at h
  unfold OrderOne.Shift.I at i j k l
  rw [functional_mono,functional_mono]
  by_cases hu : max i.val k.val ≤ max j.val l.val
  · left; exact F.tiers (max j.val l.val - 4) (by omega) _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  · right; exact F.tiers (max i.val k.val - 4) (by omega) _ _ _ _ (by omega) (by omega) (by omega) (by omega)

omit [CharP K 2] in
lemma Basic.half (F : Basic D J) (key : Key D J) :
    ∃ N ∈ spanCap, Half (eval J) N ∧ D.quad D.lift (PoleCoefficients.halfKey (eval J) N) = 0 := by
  let W := eval J
  let M := spanCap (K:=K) ⊓ LinearMap.ker (functional (a:=4) (d:=5) D W)
  let S := LinearMap.id (R:=K) (M:=Func K) + EvenStage.flip
  have le : eval J ∈ M.map S := by
    apply F.pairs
    intro i j k l ne
    have hf := F.cap i j k l ne
    have hf' := F.cap j i l k (by rwa [F.alt.1 j i l k])
    rcases key _ _ _ _ ne with x|x
    · refine ⟨mono i.val k.val j.val l.val,⟨Submodule.subset_span ⟨_,_,_,_,hf,rfl⟩,x⟩,?_⟩
      funext u s v y
      change mono i.val k.val j.val l.val u s v y + mono i.val k.val j.val l.val v y u s = _
      simp only [Pi.add_apply,mono]; ring
    · refine ⟨mono j.val l.val i.val k.val,⟨Submodule.subset_span ⟨_,_,_,_,hf',rfl⟩,x⟩,?_⟩
      funext u s v y
      change mono j.val l.val i.val k.val u s v y + mono j.val l.val i.val k.val v y u s = _
      simp only [Pi.add_apply,mono]; ring
  obtain ⟨N,⟨hn,hz⟩,he⟩ := le
  refine ⟨N,hn,?_,hz⟩
  intro u s v y; rw [← he]; rfl

theorem Basic.col_trace (F : Basic D J) (ind : D.JointIndependent)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {P : Pairing K 9 10} (hp : Path P) (hl : D.lift = lift D.matrix P)
    (bin : ∀ p i q j, D.lift p i q j ^ 2 = D.lift p i q j) (hkey : Key D J) :
    Data.ColumnTrace (m:=4) (n:=5) D adj (eval J) := by
  obtain ⟨N,n,h,key⟩ := F.half hkey
  exact Column.trace_of_half (a:=4) (d:=5) D (eval J) N ind h (prod_span F.span_mem n)
    F.cross ho adj hp hl bin key

theorem Fits.col_trace (F : Fits D J) (ind : D.JointIndependent)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {P : Pairing K 9 10} (hp : Path P) (hl : D.lift = lift D.matrix P)
    (bin : ∀ p i q j, D.lift p i q j ^ 2 = D.lift p i q j) :
    Data.ColumnTrace (m:=4) (n:=5) D adj (eval J) := by
  exact F.basic.col_trace ind ho adj hp hl bin F.key

#print axioms Fits.col_trace
end
end Harborth.EvenStage.Ten
