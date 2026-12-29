import FourColumnInversionDefs

namespace Harborth.BasePaper.Spoke.Four.Packing
open NoPole Harborth.ParallelSmallOdd Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] {a h : ℕ}

def vert (p : I a h) : Fin 4 := ⟨expU p,by unfold expU hor; omega⟩
def horiz (p : I a h) : Fin (a+2) := ⟨hor p,by unfold hor; omega⟩

lemma active_pair {p q : I a h} (e : 2*h+1 ≤ p.k+q.k) :
    h ≤ p.k+1 ∧ h ≤ q.k+1 ∧ expU p + expU q ≤ 3 := by
  have := p.hk
  have := q.hk
  unfold expU hor col
  omega

lemma inj {p q : I a h} (hp : h ≤ p.k+1) (hq : h ≤ q.k+1)
    (ev : vert p = vert q) (eh : horiz p = horiz q) : p = q := by
  have v : expU p = expU q := congrArg Fin.val ev
  have w : hor p = hor q := congrArg Fin.val eh
  have := p.hk
  have := q.hk
  have := p.hj
  have := q.hj
  unfold expU at v
  unfold hor col at v w
  exact Index.ext (by omega) (by omega)

def atom (p q : I a h) : NoPole.Tensor K (a+1) 3 :=
  fun i j => if i = vert p ∧ j = vert q then monoBiv (horiz p) (horiz q) else 0

def table (A : I a h → I a h → K) : NoPole.Tensor K (a+1) 3 :=
  ∑ p, ∑ q, A p q • atom p q

theorem entry (A : I a h → I a h → K) (sp : Supported A) (p q : I a h) (ne : A p q ≠ 0) :
    table A (vert p) (vert q) (horiz p) (horiz q) = A p q := by
  obtain ⟨hp,hq,_⟩ := active_pair (sp _ _ ne)
  have off (r s : I a h) (diff : r ≠ p ∨ s ≠ q) :
      (A r s • atom (K := K) r s) (vert p) (vert q) (horiz p) (horiz q) = 0 := by
    by_cases hA : A r s = 0
    · simp [hA]
    obtain ⟨hr,hs,_⟩ := active_pair (sp _ _ hA)
    simp only [Pi.smul_apply,smul_eq_mul,atom]
    split
    · rename_i e
      have nn : ¬ (horiz p = horiz r ∧ horiz q = horiz s) := by
        rintro ⟨a,b⟩
        exact diff.elim (fun d => d (inj hp hr e.1 a).symm) (fun d => d (inj hq hs e.2 b).symm)
      simp [monoBiv,nn]
    · simp
  simp only [table,Finset.sum_apply]
  rw [sum_eq_single_of_mem p (mem_univ _) (fun r _ hr => sum_eq_zero fun s _ => off r s (.inl hr)),
    sum_eq_single_of_mem q (mem_univ _) (fun s _ hs => off p s (.inr hs))]
  simp [atom,monoBiv]

theorem table_ne (A : I a h → I a h → K) (ne : A ≠ 0) (sp : Supported A) :
    table A ≠ 0 := by
  intro z
  apply ne
  funext p q
  by_contra e
  have t := entry A sp p q e
  rw [z] at t
  exact e t.symm

theorem total (A : I a h → I a h → K) (sp : Supported A)
    (i j : Fin 4) (hi : 3 < i.val+j.val) : table A i j = 0 := by
  simp only [table,Finset.sum_apply,Pi.smul_apply]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  by_cases n : A p q = 0
  · simp [n]
  have t := (active_pair (sp p q n)).2.2
  have e : ¬(i = vert p ∧ j = vert q) := by
    rintro ⟨rfl,rfl⟩
    exact Nat.not_lt_of_ge t hi
  simp [atom,e]

#print axioms table_ne
#print axioms total
end
end Harborth.BasePaper.Spoke.Four.Packing
