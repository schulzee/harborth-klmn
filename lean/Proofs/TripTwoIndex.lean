import TripArc
import ArcDefs

/-! Match the cyclic orientation of genuine tripartite edges with the
    rectangular K₂ grid. Missing cells are not counted. -/
namespace Harborth.TripArc.TwoIndex
open Harborth.Upper Harborth.Two Harborth.Two.GridModel Harborth.Two.Support
open scoped Classical
noncomputable section
variable {m n : ℕ}

theorem live_grid (e : Edge 2 m n) : Arc.realEdge (gridEdge e) := by
  rcases e with ⟨i,j⟩ | (⟨j,k⟩|⟨k,i⟩) <;> simp [Arc.realEdge,live,lab,labels,gridEdge]

theorem grid_inj : Function.Injective (@gridEdge m n) := by
  intro e d h
  have hs := congrArg (@src m n) h
  have ht := congrArg (@dst m n) h
  rcases e with ⟨i,j⟩ | (⟨j,k⟩|⟨k,i⟩) <;>
    rcases d with ⟨u,v⟩ | (⟨u,v⟩|⟨u,v⟩) <;>
      simp only [gridEdge,src,dst,source_ordinary,target_ordinary,source_special,
        target_special,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at hs ht <;>
      simp_all

theorem live_cover {e : Cell m n} (h : Arc.realEdge e) : ∃ i, e = gridEdge i := by
  obtain ⟨i,j⟩ := e
  rcases casesRow i with rfl | rfl | ⟨u,rfl⟩ <;>
    rcases casesRow j with rfl | rfl | ⟨v,rfl⟩
  · exact (h ⟨.inl rfl,.inl rfl⟩).elim
  · exact (h ⟨.inl rfl,.inr rfl⟩).elim
  · exact ⟨.inr (.inr (v,0)),rfl⟩
  · exact (h ⟨.inr rfl,.inl rfl⟩).elim
  · exact (h ⟨.inr rfl,.inr rfl⟩).elim
  · exact ⟨.inr (.inr (v,1)),rfl⟩
  · exact ⟨.inl (0,u),rfl⟩
  · exact ⟨.inl (1,u),rfl⟩
  · exact ⟨.inr (.inl (u,v)),rfl⟩

theorem free_iff (e d : Edge 2 m n) :
    Arc.free (gridEdge e) (gridEdge d) ↔ Separate e d := by
  constructor
  · intro h
    have t := free_endpoints h
    rcases oriented e with ⟨p,q⟩|⟨p,q⟩ <;> rcases oriented d with ⟨u,v⟩|⟨u,v⟩ <;>
      rw [p,q,u,v] at t <;> unfold Separate <;> tauto
  · intro h
    by_contra fail
    have t := Polygonal.adjacent (live_grid e) (live_grid d) fail
    unfold Separate at h
    rcases oriented e with ⟨p,q⟩|⟨p,q⟩ <;> rcases oriented d with ⟨u,v⟩|⟨u,v⟩ <;>
      rw [p,q,u,v] at t <;> rcases t with a|a|a|a <;> grind

theorem sum_grid (g : Cell m n → ℕ) (zero : ∀ e, ¬ Arc.realEdge e → g e = 0) :
    (∑ e, g e) = ∑ i : Edge 2 m n, g (gridEdge i) := by
  rw [← sum_live nodes nodes node_inj node_inj]
  apply Finset.sum_congr rfl
  intro e _
  split
  · next h => exact zero _ (fun a => a h)
  · rfl

theorem count_iff (D : TripArc.Drawing 2 m n) (G : Arc.Drawing m n)
    (eq : ∀ e, Set.range (G.arc (gridEdge e)) = Set.range (D.arc e)) :
    Arc.count G = TripArc.count D := by
  unfold Arc.count TripArc.count
  congr 1
  rw [sum_grid _ (by
    intro e h
    apply Finset.sum_eq_zero
    intro d _
    exact if_neg (fun k => h k.1.2.2.1))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [sum_grid _ (by intro d hd; exact if_neg (fun k => hd k.1.2.2.2.1))]
  exact Finset.sum_congr rfl fun d _ => by
    simp only [Arc.hits,TripArc.hits,free_iff,eq]
    split
    · next h => exact (if_pos h).symm
    · next h => exact (if_neg h).symm

def direction (e : Edge 2 m n) : unitInterval → unitInterval :=
  if src (gridEdge e) = (ends e).1 then id else unitInterval.symm

lemma dir_cont (e : Edge 2 m n) : Continuous (direction e) := by
  unfold direction; split
  · exact continuous_id
  · exact unitInterval.continuous_symm

lemma dir_bij (e : Edge 2 m n) : Function.Bijective (direction e) := by
  unfold direction; split
  · exact Function.bijective_id
  · exact unitInterval.symm_bijective

lemma dir_cases (e : Edge 2 m n) :
    (src (gridEdge e) = (ends e).1 ∧ dst (gridEdge e) = (ends e).2 ∧ direction e = id) ∨
    (src (gridEdge e) = (ends e).2 ∧ dst (gridEdge e) = (ends e).1 ∧ direction e = unitInterval.symm) := by
  rcases oriented e with ⟨p,q⟩|⟨p,q⟩
  · exact .inl ⟨p,q,if_pos p⟩
  · exact .inr ⟨p,q,if_neg (fun h => Upper.edge_color e (congrArg color (h.symm.trans p)))⟩

lemma dir_range (e : Edge 2 m n) (g : unitInterval → Point) :
    Set.range (g ∘ direction e) = Set.range g := by
  rw [Set.range_comp, (dir_bij e).2.range_eq,Set.image_univ]

#print axioms count_iff
end
end Harborth.TripArc.TwoIndex
