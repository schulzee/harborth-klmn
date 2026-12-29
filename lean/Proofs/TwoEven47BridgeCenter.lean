import TwoEven47BridgeInput
import TwoEven47DualMiddle
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 Finset
noncomputable section
variable {a b j i : ℕ} {G : B1 a b} {T U V : Tail a b} {D : Poly a b}
set_option maxHeartbeats 1000000

def CentralPiece (G : B1 a b) (P : Poly a b) : Prop :=
  P ∈ central a b ∧ P ∈ span a b (capA a b) ∧ P ∈ edgeSpace G

theorem central_table {L : Ordered.Slot a b} (hl : L ∈ Grid.center G) :
    ∃ C : Poly a b, tab C = L ∧ CentralPiece G C ∧ CentralPiece (dual G) (swap (rev C)) := by
  obtain ⟨m,hm,r,hr,rfl⟩ := Submodule.mem_sup.mp hl
  obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hm
  obtain ⟨P,hP,eP⟩ := from_table hp
  obtain ⟨Q,hQ,eQ⟩ := from_table (show q ∈ Grid.ASpace a b from hq.1)
  obtain ⟨R,hR,eR⟩ := from_table (show r ∈ Grid.BSpace a b from hr.1)
  refine ⟨P+Q+R,by rw [map_add,map_add,eP,eQ,eR],?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · unfold central
      exact Submodule.add_mem _ (Submodule.add_mem _ (span_mono (by simp only [Grid.core];intros;omega) hP)
        (span_mono (by simp only [Grid.fringeA];intros;omega) hQ))
        (span_mono (by simp only [Grid.fringeB];intros;omega) hR)
    · exact Submodule.add_mem _ (Submodule.add_mem _ (span_mono (by simp only [Grid.core,capA];intros;omega) hP)
        (span_mono (by simp only [Grid.fringeA,capA];intros;omega) hQ))
        (span_mono (by simp only [Grid.fringeB,capA];intros;omega) hR)
    · refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left ?_)
        (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_left ?_)
      · exact span_mono (by simp only [Grid.core];intros;omega) hP
      · change tab Q ∈ weakA G
        rw [eQ]
        exact ⟨hq.1, fun L hL => hq.2 L (Submodule.mem_sup_left hL)⟩
      · exact span_mono (by simp only [Grid.fringeB];intros;omega) hR
  · have aux {P : Pred} {f : Poly a b} (h : f ∈ span a b P) :
        swap (rev f) ∈ span b a (fun x y s t => P t s y x) :=
      span_swap (span_rev (Q:=fun x y s t => P s t x y) h (by intros;assumption)) (by intros;assumption)
    have hp' := aux hP
    have hq' := aux hQ
    have hr' := aux hR
    simp only [rev,map_add]
    change CentralPiece _ (swap (rev P) + swap (rev Q) + swap (rev R))
    refine ⟨?_,?_,?_⟩
    · unfold central
      exact Submodule.add_mem _ (Submodule.add_mem _ (span_mono (by simp only [Grid.core];intros;omega) hp')
        (span_mono (by simp only [Grid.fringeA];intros;omega) hq'))
        (span_mono (by simp only [Grid.fringeB];intros;omega) hr')
    · exact Submodule.add_mem _ (Submodule.add_mem _ (span_mono (by simp only [Grid.core,capA];intros;omega) hp')
        (span_mono (by simp only [Grid.fringeA,capA];intros;omega) hq'))
        (span_mono (by simp only [Grid.fringeB,capA];intros;omega) hr')
    · refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left ?_)
        (Submodule.mem_sup_left ?_)) (Submodule.mem_sup_right ?_)
      · exact span_mono (by simp only [Grid.core];intros;omega) hp'
      · exact span_mono (by simp only [Grid.fringeA];intros;omega) hq'
      · change tab (swap (rev R)) ∈ weakA (dual G)
        rw [tab_swap,tab_rev,eR]
        exact Exchange.rev_middleB hr
#print axioms central_table

end
end Harborth.TwoEven47.Inject
