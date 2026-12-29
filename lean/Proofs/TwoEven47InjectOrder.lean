import TwoEven47InjectSystem
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
structure Index where
  i : ℕ
  x : ℕ
  y : ℕ
  s : ℕ
  t : ℕ

namespace Index
def n (p : Index) := p.y+p.t
def D (a : ℕ) (p : Index) := 2*a+p.i-(p.x+p.s+2)
def ok (a b : ℕ) (p : Index) := box a b p.i p.x p.y p.s p.t
def weight (a : ℕ) (p : Index) := if p.i ≤ p.n then p.D a else min (p.D a) p.i
def stage (N : ℕ) (p : Index) := if p.i ≤ p.n+1 then N else p.n
def rank (a : ℕ) (p : Index) := if p.i ≤ p.n+1 then p.weight a else 0

theorem maximize {U : Type} {V : U → Prop} (r : U → ℕ) (h : ∃ p, V p)
    (N : ℕ) (b : ∀ p, V p → r p ≤ N) :
    ∃ p, V p ∧ ∀ q, V q → r q ≤ r p := by
  classical
  let T := (range (N+1)).filter (fun k => ∃ p, V p ∧ r p = k)
  have mem (p) (hp : V p) : r p ∈ T :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (b p hp)),p,hp,rfl⟩
  obtain ⟨u,hu⟩ := h
  have ne : T.Nonempty := ⟨_,mem u hu⟩
  obtain ⟨p,hp,e⟩ := (mem_filter.mp (max'_mem T ne)).2
  exact ⟨p,hp,fun q hq => by rw [e]; exact le_max' T _ (mem q hq)⟩

def Prior (a N : ℕ) (p q : Index) : Prop :=
  q.stage N > p.stage N ∨
    (q.stage N = p.stage N ∧ (q.rank a > p.rank a ∨
      (q.rank a = p.rank a ∧ (q.i > p.i ∨ (q.i = p.i ∧ q.s < p.s)))))

theorem top {V : Index → Prop} (h : ∃ p, V p)
    (a N : ℕ) (b : ∀ p, V p → p.i < N ∧ p.s < a) :
    ∃ p, V p ∧ ∀ q, Prior a N p q → ¬ V q := by
  obtain ⟨u,hu,mu⟩ := maximize (stage N) h N (by
    intro p hp; have := b p hp; unfold stage; split <;> omega)
  let U := fun p => V p ∧ stage N p = stage N u
  obtain ⟨v,hv,mv⟩ := maximize (rank a) (V:=U) ⟨u,hu,rfl⟩ (2*a+N) (by
    intro p hp; have := b p hp.1; unfold rank weight D; split_ifs <;> omega)
  let W := fun p => U p ∧ rank a p = rank a v
  obtain ⟨w,hw,mw⟩ := maximize i (V:=W) ⟨v,hv,rfl⟩ N (by
    intro p hp; exact (b p hp.1.1).1.le)
  let Z := fun p => W p ∧ p.i = w.i
  obtain ⟨z,hz,mz⟩ := maximize (fun p => a-p.s) (V:=Z) ⟨w,hw,rfl⟩ a
    (fun p _ => Nat.sub_le _ _)
  obtain ⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩ := hz
  refine ⟨z,h₀,?_⟩
  intro q prior hq
  rcases prior with lt|⟨e,lt|⟨f,lt|⟨g,lt⟩⟩⟩
  · have := mu q hq; omega
  · have := mv q ⟨hq,e.trans h₁⟩; omega
  · have := mw q ⟨⟨hq,e.trans h₁⟩,f.trans h₂⟩; omega
  · have := mz q ⟨⟨⟨hq,e.trans h₁⟩,f.trans h₂⟩,g.trans h₃⟩
    have := (b z h₀).2
    omega

theorem prior_shift {p q : Index} {a N : ℕ} (h : p.i < N)
    (hi : q.i = p.i+1) (hn : q.n = p.n+1) (hd : q.D a = p.D a) :
    Prior a N p q := by
  unfold Prior stage rank weight
  split_ifs <;> omega

theorem prior_diag {p q : Index} {a N : ℕ}
    (hi : p.i ≤ p.n) (hk : p.i ≤ q.i) (hn : q.n+p.i = p.n+q.i)
    (hd : q.D a = p.D a) (hs : p.i = q.i → q.s < p.s) : Prior a N p q := by
  unfold Prior stage rank weight
  split_ifs <;> omega

theorem prior_row {p q : Index} {a N : ℕ}
    (hi : q.i = p.i) (hn : q.n = p.n) (hd : q.D a = p.D a)
    (hs : q.s < p.s) : Prior a N p q := by
  unfold Prior stage rank weight
  rw [hi,hn,hd]
  simp [hs]

#print axioms top
end Index
open Index
variable {G : B1 a b} {S : Tail a b}
def phi (G : B1 a b) (S : Tail a b) (p : Index) :=
  M G (xi*S.r p.i * mono p.x p.y p.s p.t)

theorem adjacent (H : Regular G S) {i x y s t : ℕ}
    (h : tbox a b i x y s t) :
    phi G S ⟨i,x,y+1,s,t⟩ = phi G S ⟨i,x,y,s,t+1⟩ := by
  apply CharTwo.add_eq_zero.mp
  unfold phi
  rw [← map_add]
  convert H.van i _ (mono_mem h) using 2
  simp only [mono,pow_succ,wz,xi]; ring

theorem relocate (H : Regular G S) {i x y s t u v : ℕ}
    (h : box a b i x y s t) (hu : u < b+i) (hv : v ≤ b) (he : y+t=u+v) :
    phi G S ⟨i,x,y,s,t⟩ = phi G S ⟨i,x,u,s,v⟩ := by
  have aux : ∀ d y t u v, box a b i x y s t → u < b+i → v ≤ b → y+t=u+v → y+d=u →
      phi G S ⟨i,x,y,s,t⟩ = phi G S ⟨i,x,u,s,v⟩ := by
    intro d; induction d with
    | zero => intro y t u v _ _ _ ht hy; rw [show y=u by omega,show t=v by omega]
    | succ d ih =>
      intro y t u v ht hu hv hn hy
      cases t with
      | zero => omega
      | succ t =>
        unfold box at ht
        exact (adjacent H (show tbox a b i x y s t by unfold tbox; omega)).symm.trans
          (ih (y+1) t u v (by unfold box; omega) hu hv (by omega) (by omega))
  rcases le_total y u with l|l
  · exact aux (u-y) y t u v h hu hv he (by omega)
  · unfold box at h
    exact (aux (y-u) u v y t (by unfold box; omega) (by omega) (by omega) he.symm (by omega)).symm

theorem advance (H : Regular G S) {i x y s t : ℕ}
    (h : box a b i x y s t) (hs : s+1 < a) (ht : t < b) :
    phi G S ⟨i,x,y,s,t⟩ = phi G S ⟨i+1,x,y,s+1,t+1⟩ := by
  have k : xi * S.e i * mono x y s t ∈ span a b (fun _ _ s t => s+1 < 2*a ∧ t+1 < 2*b) := by
    have hx : (xi : Poly a b) ∈ span a b (fun _ _ s t => s ≤ 1 ∧ t = 0) := by
      rw [show (xi : Poly a b) = mono 1 0 0 0 + mono 0 0 1 0 by simp [xi,mono]]
      exact Submodule.add_mem _ (mono_mem (by decide)) (mono_mem (by decide))
    have m : xi * S.e i ∈ span a b (fun _ _ s t => s ≤ a ∧ t < b) :=
      span_mul hx (H.size i) (by unfold dim; intros; omega)
    exact span_mul m (mono_mem (P:=fun _ _ r w => r+1 < a ∧ w < b) ⟨hs,ht⟩) (by intros; omega)
  simp only [phi]
  rw [S.recurs i,mul_add,add_mul,map_add,free_target G k,zero_add]
  congr 1
  simp only [mono,v,pow_succ]; ring

theorem next_test (hb : 2 ≤ b) (H : Regular G S) {p : Index} (hp : p.ok a b)
    (hs : p.s+1 < a) :
    ∃ q : Index, q.ok a b ∧ q.i = p.i+1 ∧ q.n = p.n+1 ∧ q.D a = p.D a ∧
      phi G S p = phi G S q := by
  obtain ⟨i,x,y,s,t⟩ := p
  simp only [ok,box] at hp
  simp only at hs
  let w := min t (b-1)
  let z := y+t-w
  refine ⟨⟨i+1,x,z,s+1,w+1⟩,?_,rfl,?_,?_,?_⟩
  · simp only [ok,box,z,w]; omega
  · simp only [n,z,w]; omega
  · simp only [D]; omega
  · exact (relocate H hp (u:=z) (v:=w) (by unfold z w; omega)
      (by unfold w; omega) (by unfold z w; omega)).trans
        (advance H (by unfold box z w; omega) hs (by unfold w; omega))

#print axioms next_test

end
end Harborth.TwoEven47.Inject
