import TripArc
import HarborthArc

/-! A simultaneous perturbation of a subdivision of every continuous arc.
The perturbed walks preserve all independent nonmeetings. Their independent
pairs are in general position and no other vertex lies on a piece. -/
namespace Harborth.TripArc
open Harborth.Upper Harborth.Ribbon.Straight
open Harborth.Ribbon (Segment Walk number)
open scoped Classical
noncomputable section
variable {l m n N : ℕ}

namespace Approx
abbrev Index (l m n N : ℕ) := V l m n ⊕ (Edge l m n × Fin (N+1))

def node (e : Edge l m n) (i : Fin (N+1)) : Index l m n N :=
  if i = 0 then .inl (ends e).1 else
    if i = Fin.last N then .inl (ends e).2 else .inr (e,i)

theorem ne_ends (e : Edge l m n) : (ends e).1 ≠ (ends e).2 :=
  fun h => edge_color e (congrArg color h)

theorem node_inj (e : Edge l m n) : Function.Injective (node (N:=N) e) := by
  intro i j h
  unfold node at h
  split_ifs at h <;> simp_all [ne_ends, (ne_ends e).symm]

theorem free_ne {e d : Edge l m n} (h : Separate e d) (i j : Fin (N+1)) :
    node e i ≠ node d j := by
  have ne : e ≠ d := fun eq => h.1 (congrArg (fun x => (ends x).1) eq)
  unfold node
  split_ifs <;> simp [h.1,h.2.1,h.2.2.1,h.2.2.2,ne]

theorem vertex_ne (e : Edge l m n) (i : Fin (N+1)) (v : V l m n)
    (h : v ≠ (ends e).1) (k : v ≠ (ends e).2) :
    node e i ≠ .inl v := by
  unfold node
  split_ifs <;> simp [h.symm,k.symm]

end Approx
open Approx

theorem approximate_general (D : Drawing l m n) :
    ∃ (pos : Place l m n) (p : Edge l m n → List Segment),
    Function.Injective (fun i => (pos i).1) ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → det (pos i) (pos j) (pos k) ≠ 0) ∧
    (∀ e, Walk (pos (ends e).1) (pos (ends e).2) (p e)) ∧
    (∀ e d, Separate e d → ∀ s ∈ p e, ∀ t ∈ p d, Segment.Separate s t) ∧
    (∀ e v, v ≠ (ends e).1 → v ≠ (ends e).2 → ∀ s ∈ p e,
      (pos v).1 ≠ s.l ∧ (pos v).1 ≠ s.r ∧
      (s.l < (pos v).1 → (pos v).1 < s.r → s.y (pos v).1 ≠ (pos v).2)) ∧
    (∀ e d, Separate e d → ¬hits D e d → number (p e) (p d) = 0) := by
  let A e := Set.range (D.arc e)
  have compact (e) : IsCompact (A e) := isCompact_range (D.cont e)
  obtain ⟨ε,he,gap⟩ := Arc.gap A A compact compact (fun e d => Disjoint (A e) (A d))
    (fun _ _ h => h)
  obtain ⟨N,b,hn,first,last,inside,step⟩ := Arc.sample D.arc D.cont (fun _ => 0) he
  have hn' : Fin.last N ≠ 0 := by
    intro eq
    have t := congrArg Fin.val eq
    simp at t
    omega
  let a : Index l m n N → Point := Sum.elim D.pos (fun x => b x.1 x.2)
  have placed (e) (i : Fin (N+1)) : a (node e i) = b e i := by
    unfold node
    split_ifs with hi hj
    · subst i; simp [a,first,D.start]
    · subst i; simp [a,last,D.finish]
    · rfl
  obtain ⟨q,close,x,detq⟩ := Arc.perturb a he
  let pos (v : V l m n) := q (.inl v)
  let f e (i : Fin (N+1)) := q (node e i)
  let p e := Arc.chain (f e)
  have ne (e : Edge l m n) (i : Fin N) : node e i.castSucc ≠ node e i.succ :=
    (node_inj e).ne Fin.castSucc_lt_succ.ne
  have cover (e) (s) (hs : s ∈ p e) :
      ∃ i : Fin N, s = seg (f e i.castSucc) (f e i.succ) := by
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hs
    exact ⟨i,hi.symm⟩
  have near (e) (s) (hs : s ∈ p e) (z) (hz : z ∈ Arc.trace s) :
      ∃ w ∈ A e, dist z w < 2*ε := by
    obtain ⟨i,rfl⟩ := cover e s hs
    rw [Arc.trace_seg _ _ (x.ne (ne e i))] at hz
    have bound (j) : dist (f e j) (b e j) < ε := by
      simpa only [placed] using close (node e j)
    have u : dist (f e i.castSucc) (b e i.castSucc) < 2*ε := by
      linarith [bound i.castSucc]
    have v : dist (f e i.succ) (b e i.castSucc) < 2*ε := by
      linarith [bound i.succ, step e i, dist_comm (b e i.succ) (b e i.castSucc),
        dist_triangle (f e i.succ) (b e i.succ) (b e i.castSucc)]
    obtain ⟨w,hw,distw⟩ := Arc.nearSegment u v hz
    rw [segment_same] at hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    exact ⟨_, Set.image_subset_range _ _ (inside e i.castSucc), distw⟩
  refine ⟨pos,p,fun _ _ eq => Sum.inl.inj (x eq),?_,?_,?_,?_,?_⟩
  · intro i j k ij ik jk
    exact detq _ _ _ (Sum.inl_injective.ne ij) (Sum.inl_injective.ne ik) (Sum.inl_injective.ne jk)
  · intro e
    have hw := Arc.chain_walk (f e) (fun i => x.ne (ne e i))
    have s : f e 0 = pos (ends e).1 := by simp [f,pos,node]
    have t : f e (Fin.last N) = pos (ends e).2 := by simp [f,pos,node,hn']
    rw [s,t] at hw
    exact hw
  · intro e d h s hs t ht
    obtain ⟨i,rfl⟩ := cover e s hs
    obtain ⟨j,rfl⟩ := cover d t ht
    have u := ne e i
    have v := ne d j
    have ac := free_ne h i.castSucc j.castSucc
    have ad := free_ne h i.castSucc j.succ
    have bc := free_ne h i.succ j.castSucc
    have bd := free_ne h i.succ j.succ
    exact separated (x.ne u) (x.ne v) (x.ne ac) (x.ne ad) (x.ne bc) (x.ne bd)
      (detq _ _ _ u ac bc) (detq _ _ _ u ad bd)
      (detq _ _ _ v ac.symm ad.symm) (detq _ _ _ v bc.symm bd.symm)
  · intro e v h k s hs
    obtain ⟨i,rfl⟩ := cover e s hs
    have u := ne e i
    have av := vertex_ne e i.castSucc v h k
    have bv := vertex_ne e i.succ v h k
    have endne (r : ℝ) (hr : r = (f e i.castSucc).1 ∨ r = (f e i.succ).1) :
        (pos v).1 ≠ r := by
      rcases hr with rfl|rfl
      · exact x.ne av.symm
      · exact x.ne bv.symm
    exact ⟨endne _ (eitherEnd (x.ne u)).1, endne _ (eitherEnd (x.ne u)).2,
      fun _ _ => off (x.ne u) (detq _ _ _ u av bv)⟩
  · intro e d h nothit
    have dis : Disjoint (A e) (A d) := by
      by_contra bad
      exact nothit ⟨h,bad⟩
    apply Arc.no_hits
    intro s hs t ht
    apply Set.disjoint_left.mpr
    intro z zs zt
    obtain ⟨w,hw,dw⟩ := near e s hs z zs
    obtain ⟨y,hy,dy⟩ := near d t ht z zt
    linarith [gap e d dis w hw y hy,dist_triangle_left w y z]

theorem approximate (D : Drawing l m n) :
    ∃ (pos : Place l m n) (p : Edge l m n → List Segment),
    Function.Injective (fun i => (pos i).1) ∧
    (∀ e, Walk (pos (ends e).1) (pos (ends e).2) (p e)) ∧
    (∀ e d, Separate e d → ∀ s ∈ p e, ∀ t ∈ p d, Segment.Separate s t) ∧
    (∀ e v, v ≠ (ends e).1 → v ≠ (ends e).2 → ∀ s ∈ p e,
      (pos v).1 ≠ s.l ∧ (pos v).1 ≠ s.r ∧
      (s.l < (pos v).1 → (pos v).1 < s.r → s.y (pos v).1 ≠ (pos v).2)) ∧
    (∀ e d, Separate e d → ¬hits D e d → number (p e) (p d) = 0) := by
  obtain ⟨pos,p,hx,_,h⟩ := approximate_general D
  exact ⟨pos,p,hx,h⟩

#print axioms approximate_general
#print axioms approximate
end
end Harborth.TripArc
