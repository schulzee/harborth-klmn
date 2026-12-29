import TripStarsTail
import TripStarsIndex
import ArcTube
import ArcSample
import ArcPerturb
namespace Harborth.TripArc.Dart
open Harborth.Ribbon.Straight
open Harborth.Arc (sample perturb nearSegment gap trace trace_seg)
local notation "Point" => ℝ × ℝ
open scoped Classical
noncomputable section
variable {l m n N : ℕ}

def placeNodes (D : Drawing l m n) (p : H l m n → Fin (N+1) → Point) :
    Idx l m n N → Point
  | .inl (.inl v) => D.pos v
  | .inl (.inr e) => D.arc e (mid 1)
  | .inr (e,i) => p e i.castSucc

theorem place_idx (D : Drawing l m n) (p : H l m n → Fin (N+1) → Point)
    (last : ∀ e, p e (Fin.last N) = half D e 1) (e : H l m n) (i : Fin (N+1)) :
    placeNodes D p (idx e i) = p e i := by
  cases i using Fin.lastCases with
  | last => simp [idx,placeNodes,last,finish]
  | cast j => simp [idx,placeNodes]

theorem nearby (D : Drawing l m n) (t : H l m n → unitInterval)
    {ε : ℝ} (hε : 0 < ε) (p : H l m n → Fin (N+1) → Point)
    (first : ∀ e, p e 0 = half D e (t e))
    (last : ∀ e, p e (Fin.last N) = half D e 1)
    (inside : ∀ e i, p e i ∈ tailSet D t e)
    (step : ∀ e (i : Fin N), dist (p e i.castSucc) (p e i.succ) < ε)
    (q : Idx l m n N → Point) (close : ∀ i, dist (q i) (placeNodes D p i) < ε)
    (hx : Function.Injective fun i => (q i).1)
    (e : H l m n) (i : Fin (N+1)) (neq : nodes e i.castSucc ≠ nodes e i.succ)
    (z : Point) (hz : z ∈ trace (part q e i)) :
    ∃ a ∈ fullSet D t e, (i ≠ 0 → a ∈ tailSet D t e) ∧ dist z a < 2*ε := by
  rw [part,trace_seg _ _ (hx.ne neq)] at hz
  have bound (j : Fin (N+1)) : dist (q (idx e j)) (p e j) < ε := by
    simpa only [place_idx D p last] using close (idx e j)
  cases i using Fin.cases with
  | zero =>
    have a : dist (q (head e)) (half D e 0) < ε := by
      rw [start]; exact close (head e)
    have b := bound 0
    rw [first] at b
    obtain ⟨w,c,d⟩ := nearSegment a b hz
    exact ⟨w,.inl c,by simp,by linarith⟩
  | succ j =>
    have a : dist (q (idx e j.castSucc)) (p e j.castSucc) < 2*ε := by
      linarith [bound j.castSucc]
    have b : dist (q (idx e j.succ)) (p e j.castSucc) < 2*ε := by
      linarith [dist_triangle (q (idx e j.succ)) (p e j.succ) (p e j.castSucc),
        bound j.succ, step e j, dist_comm (p e j.succ) (p e j.castSucc)]
    obtain ⟨w,c,d⟩ := nearSegment a b hz
    rw [segment_same] at c
    obtain rfl := Set.mem_singleton_iff.mp c
    exact ⟨_, .inr (inside e j.castSucc), fun _ => inside e j.castSucc,d⟩

theorem build (D : Drawing l m n) : ∃ N, Nonempty (Mesh D N) := by
  obtain ⟨t,hfar,hstar⟩ := trim D
  have ct (e) : IsCompact (tailSet D t e) := isClosed_Ici.isCompact.image (cont D e)
  have cf (e) : IsCompact (fullSet D t e) := by
    unfold fullSet
    rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).union (ct e)
  obtain ⟨a,ha,gf⟩ := gap _ _ cf cf
    (fun e d => Disjoint (Set.range (half D e)) (Set.range (half D d)))
    (fun e d h => hfar e d h)
  obtain ⟨b,hb,gs⟩ := gap _ _ ct cf siblings hstar
  let ε := min a b
  have he : 0 < ε := lt_min ha hb
  obtain ⟨N,p,hn,first,last,inside,step⟩ := sample (half D) (cont D) t he
  obtain ⟨q,close,hx,det⟩ := perturb (placeNodes D p) he
  have near (e : H l m n) (i : Fin (N+1)) :=
    nearby D t he p first last inside step q close hx e i ((node_inj e).ne (by intro h; have z := congrArg Fin.val h; simp at z))
  refine ⟨N,⟨⟨hn,q,hx,det,?_,?_⟩⟩⟩
  · intro e d s i j
    apply Set.disjoint_left.mpr
    intro z u v
    obtain ⟨x,u',_,dx⟩ := near e i z u
    obtain ⟨y,v',_,dy⟩ := near d j z v
    linarith [gf e d s x u' y v', dist_triangle_left x y z, show ε ≤ a from min_le_left _ _]
  · intro e d s i j ne
    apply Set.disjoint_left.mpr
    intro z u v
    obtain ⟨x,_,u',dx⟩ := near e i z u
    obtain ⟨y,v',_,dy⟩ := near d j z v
    linarith [gs e d s x (u' ne) y v', dist_triangle_left x y z, show ε ≤ b from min_le_right _ _]

#print axioms build
end
end Harborth.TripArc.Dart
