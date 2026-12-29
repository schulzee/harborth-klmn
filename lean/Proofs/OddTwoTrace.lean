import OddTwoHalfTrace
namespace Harborth.EvenStage.OddTwo
open Harborth.PoleCoefficients Finset
noncomputable section
variable {K : Type} [Field K] {m d : ℕ} {D : Data K (2*m+1) (2*d)} {J : Arr K m d}

def SimpleCap (m d f g e h : ℕ) :=
  f+g+2 ≤ 2*d ∧ e+h+2 ≤ 2*m ∧ f+h+3 ≤ m+d ∧ e+g+3 ≤ m+d

def spanCap (m d : ℕ) : Submodule K (Func K) :=
  Submodule.span K {W | ∃ f e g h, SimpleCap m d f g e h ∧ W = mono f e g h}

lemma prod_span {W N : Func K} (hW : W ∈ spanCap m d) (hN : N ∈ spanCap m d) :
    W * N ∈ Product m d := by
  induction hW using Submodule.span_induction with
  | mem M hm =>
    obtain ⟨f,e,g,h,hw,rfl⟩ := hm
    induction hN using Submodule.span_induction with
    | mem N hn =>
      obtain ⟨r,k,t,l,hn,rfl⟩ := hn
      unfold SimpleCap at hw hn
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



lemma half_of_keys (alt : OrderOne.Shift.Alt4 J)
    (cap : ∀ i j k l, J i j k l ≠ 0 → SimpleCap m d i.val j.val k.val l.val)
    (keys : ∀ i j k l, J i j k l ≠ 0 →
      functional D (eval J) (mono i.val k.val j.val l.val) = 0 ∨
      functional D (eval J) (mono j.val l.val i.val k.val) = 0) :
    ∃ N, Half (eval J) N ∧ eval J*N ∈ Product m d ∧
      D.quad D.lift (PoleCoefficients.halfKey (eval J) N) = 0 := by
  let M := spanCap (K:=K) m d ⊓ LinearMap.ker (functional D (eval J))
  let S := LinearMap.id (R:=K) (M:=Func K) + EvenStage.flip
  have mem (i j k l) (h : J i j k l ≠ 0) :
      (mono i.val k.val j.val l.val : Func K) ∈ spanCap m d :=
    Submodule.subset_span ⟨_,_,_,_,cap i j k l h,rfl⟩
  have e : eval J ∈ spanCap m d :=
    pairs_of_alt alt _ fun i j k l h => Submodule.add_mem _ (mem i j k l h)
      (mem j i l k (by rwa [alt.1 j i l k]))
  have g : eval J ∈ M.map S := by
    apply pairs_of_alt alt
    intro i j k l h
    rcases keys i j k l h with x|x
    · refine ⟨mono i.val k.val j.val l.val,⟨mem i j k l h,x⟩,?_⟩
      funext u s v y
      change mono i.val k.val j.val l.val u s v y + mono i.val k.val j.val l.val v y u s = _
      simp only [Pi.add_apply,mono]; ring
    · refine ⟨mono j.val l.val i.val k.val,⟨mem j i l k (by rwa [alt.1 j i l k]),x⟩,?_⟩
      funext u s v y
      change mono j.val l.val i.val k.val u s v y + mono j.val l.val i.val k.val v y u s = _
      simp only [Pi.add_apply,mono]; ring
  obtain ⟨N,⟨hn,hz⟩,he⟩ := g
  refine ⟨N,?_,prod_span e hn,hz⟩
  intro u s v y; rw [← he]; rfl

variable [CharP K 2]

lemma functional_eq (W : Func K) (f e g h : ℕ) :
    functional D W (mono f e g h) =
      D.quad D.lift (fun u s v y => (u+v)*(s+y)*W u s v y*u^f*v^g*s^e*y^h) := by
  simp only [functional,LinearMap.comp_apply,LinearMap.mul_apply']
  congr 1
  funext u s v y
  simp only [Pi.mul_apply,mono,CharTwo.sub_eq_add]
  ring

set_option maxHeartbeats 1300000
theorem Fits.row_trace (F : Fits D J) (ind : D.JointIndependent)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {P : Pairing K (2*m+1) (2*d)} (hp : Path P) (hl : D.lift = lift D.matrix P)
    (bin : ∀ p i q j, D.lift p i q j ^ 2 = D.lift p i q j) :
    Data.RowTrace (a:=m) (d:=d) D adj (eval J) := by
  have cap (i j k l) (ne : J i j k l ≠ 0) : SimpleCap m d i.val j.val k.val l.val := by
    have c := F.cap i j k l ne
    simp only [Cap,Side] at c
    unfold SimpleCap
    omega
  have keys (i j k l) (ne : J i j k l ≠ 0) :
      functional D (eval J) (mono i.val k.val j.val l.val) = 0 ∨
      functional D (eval J) (mono j.val l.val i.val k.val) = 0 := by
    have c := cap i j k l ne
    unfold SimpleCap at c
    have ii : i.val ≤ d+1 := Nat.le_of_lt_succ i.isLt
    have jj : j.val ≤ d+1 := Nat.le_of_lt_succ j.isLt
    have kk : k.val ≤ m+1 := Nat.le_of_lt_succ k.isLt
    have ll : l.val ≤ m+1 := Nat.le_of_lt_succ l.isLt
    rw [functional_eq,functional_eq]
    by_cases h : max (i.val+m+1) (k.val+d) ≤ max (j.val+m+1) (l.val+d)
    · left; exact F.keys (max (j.val+1-d) (l.val-m)) (by omega)
        _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    · right; exact F.keys (max (i.val+1-d) (k.val-m)) (by omega)
        _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  obtain ⟨N,h,prod,key⟩ := half_of_keys F.alt cap keys
  exact trace_of_half D ind ho adj hp hl bin h prod F.cross key

#print axioms Fits.row_trace
end
end Harborth.EvenStage.OddTwo
