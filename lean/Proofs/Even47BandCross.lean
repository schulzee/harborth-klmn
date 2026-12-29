import Even47BandLine

/-! A rectangular array at a crossing of two straight subarcs.
Small independent ordered offsets yield exactly one distinct transverse
crossing for each pair of strands, all inside the prescribed open sets. -/
namespace Harborth.Even47.Band
open Harborth.Upper Harborth.Arc.Disks Filter Topology
noncomputable section

def shifted (x y u v : Point) (s : ℝ) := Seg (shift x u s) (shift y v s)

lemma cross_near {x y z w : Point} (h : Cross x y z w) (u v a b : Point) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), Cross (shift x u p.1) (shift y v p.1)
      (shift z a p.2) (shift w b p.2) := by
  have op : IsOpen {p : ℝ × ℝ | Cross (shift x u p.1) (shift y v p.1)
      (shift z a p.2) (shift w b p.2)} := by
    unfold Cross
    rw [Set.ofPred_and]
    apply IsOpen.inter <;> apply isOpen_lt _ continuous_const <;> unfold det shift <;> fun_prop
  exact op.eventually_mem (by simpa using h)

lemma at_pair {P : ℝ × ℝ → Prop} (h : ∀ᶠ p in 𝓝 ((0:ℝ),(0:ℝ)), P p)
    {s t : ℝ → ℝ} (cs : Continuous s) (ct : Continuous t) (es : s 0 = 0) (et : t 0 = 0) :
    ∀ᶠ r in 𝓝 0, P (s r,t r) := by
  have c : Continuous (fun r => (s r,t r)) := cs.prodMk ct
  apply c.continuousAt.eventually
  simpa [es,et] using h

def offsets (t : ℕ) (r : ℝ) (i : Fin t) := r * (i.val : ℝ)

variable {x y z w u v a b : Point} {S T O P : Set Point} {F G : ℝ → Set Point}

theorem partition (h : Bundle x y S u v F) (op : IsOpen O) (sub : S ⊆ O) (t : ℕ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      (∀ i : Fin t, Polygon (shift x u (offsets t r i)) (shift y v (offsets t r i))
        (F (offsets t r i)) ∧ F (offsets t r i) ⊆ O) ∧
      Pairwise fun i j : Fin t => Disjoint (F (offsets t r i)) (F (offsets t r j)) := by
  have s (i : Fin t) : Tendsto (fun r => offsets t r i) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous (fun r => offsets t r i) := by unfold offsets; fun_prop
    simpa [offsets] using c.continuousWithinAt (s:=Set.Ioi 0) (x:=0) |>.tendsto
  have dis (i j : Fin t) : ∀ᶠ r in 𝓝[>] (0:ℝ), i < j →
      Disjoint (F (offsets t r i)) (F (offsets t r j)) := by
    filter_upwards [self_mem_nhdsWithin, ((s i).prodMk_nhds (s j)).eventually h.separate] with r hr g ij
    apply g
    exact mul_lt_mul_of_pos_left (by exact_mod_cast (show i.val < j.val from ij)) hr
  filter_upwards [eventually_all.mpr (fun i => (s i).eventually (h.poly.and (h.small O op sub))),
    eventually_all.mpr (fun i => eventually_all.mpr (dis i))] with r small d
  refine ⟨small,?_⟩
  intro i j ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact d i j h
  exact (d j i h).symm

structure Array (I J : Type) (A : I → Set Point) (B : J → Set Point) where
  center : I × J → Point
  inj : Function.Injective center
  rows : Pairwise fun i j => Disjoint (A i) (A j)
  cols : Pairwise fun i j => Disjoint (B i) (B j)
  meet : ∀ i j, A i ∩ B j = {center (i,j)}

theorem grid_crossing (h : Cross x y z w) (hu : left x y u) (hv : left x y v)
    (ha : left z w a) (hb : left z w b)
    (o : IsOpen O) (p : IsOpen P) (so : Seg x y ⊆ O) (sp : Seg z w ⊆ P) (t k : ℕ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      (∀ i, shifted x y u v (offsets t r i) ⊆ O) ∧
      (∀ j, shifted z w a b (offsets k r j) ⊆ P) ∧
      (∀ i j, Cross (shift x u (offsets t r i)) (shift y v (offsets t r i))
        (shift z a (offsets k r j)) (shift w b (offsets k r j))) ∧
      Nonempty (Array (Fin t) (Fin k) (fun i => shifted x y u v (offsets t r i))
        (fun j => shifted z w a b (offsets k r j))) := by
  have near (i : Fin t) (j : Fin k) := at_pair (cross_near h u v a b)
    (s:=fun r => offsets t r i) (t:=fun r => offsets k r j)
    (by unfold offsets; fun_prop) (by unfold offsets; fun_prop)
    (by simp [offsets]) (by simp [offsets])
  filter_upwards [partition (segment_bundle hu hv) o so t,
    partition (segment_bundle ha hb) p sp k,
    (eventually_all.mpr fun i => eventually_all.mpr (near i)).filter_mono nhdsWithin_le_nhds]
    with r rows cols cross
  refine ⟨fun i => (rows.1 i).2,fun j => (cols.1 j).2,cross,?_⟩
  choose c hit _ using fun i j => unique_chord (cross i j)
  refine ⟨⟨fun q => c q.1 q.2,?_,rows.2,cols.2,hit⟩⟩
  rintro ⟨i,j⟩ ⟨i',j'⟩ e
  change c i j = c i' j' at e
  have m := (hit i j).symm ▸ (Set.mem_singleton (c i j))
  have n := (hit i' j').symm ▸ (Set.mem_singleton (c i' j'))
  rw [e] at m
  exact Prod.ext (by_contra fun ne => Set.disjoint_left.mp (rows.2 ne) m.1 n.1)
    (by_contra fun ne => Set.disjoint_left.mp (cols.2 ne) m.2 n.2)

#print axioms partition
#print axioms grid_crossing
end
end Harborth.Even47.Band
