import ConvexDetector
import ConvexCut
import ConvexCircle
import ConvexDescent
namespace Harborth.BasePaper.Spoke.Convex
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] {a d c n : ℕ}
set_option maxHeartbeats 1400000
open scoped Classical

def sectionTri (d : ℕ) (J : Extract.Box K c n) (s : K) : Tri K (2*d) :=
  fun i j => if h : i.val < c ∧ j.val < c then
    Extract.at2 (J ⟨i.val,h.1⟩ ⟨j.val,h.2⟩) s s else 0

lemma section_value (hc : c ≤ 2*d) (J : Extract.Box K c n) (s u v : K) :
    Extract.val J u s v s = Tri.value (sectionTri d J s) u v := by
  rw [Extract.rows,Extract.at2,Tri.value]
  let ι : Fin c → Fin (2*d) := Fin.castLE hc
  have hi : Function.Injective ι := fun _ _ e => Fin.ext (congrArg (Fin.val (n:=2*d)) e)
  apply Fintype.sum_of_injective ι hi
  · intro i miss
    have h : ¬ i.val < c := fun e => miss ⟨⟨i.val,e⟩,rfl⟩
    simp [sectionTri,h]
  intro i
  apply Fintype.sum_of_injective ι hi
  · intro j miss
    have h : ¬ j.val < c := fun e => miss ⟨⟨j.val,e⟩,rfl⟩
    simp [sectionTri,h]
  intro j
  simp [sectionTri,ι]

lemma section_symm {J : Extract.Box K c n} (sy : Extract.Symm J) (s : K) :
    Tri.Sym (sectionTri d J s) := by
  intro i j
  unfold sectionTri
  split
  next h =>
    rw [dif_pos (And.symm h)]
    unfold Extract.at2
    rw [sum_comm]
    exact sum_congr rfl fun e _ => sum_congr rfl fun b _ => by rw [sy]; ring
  next h => rw [dif_neg (mt And.symm h)]

lemma section_caps {J : Extract.Box K c n} (cap : Caps a d J) (s : K) :
    Tri.Bound (sectionTri d J s) ∧ Tri.Width (a+d-2) (sectionTri d J s) := by
  suffices ∀ i j, sectionTri d J s i j ≠ 0 →
      i.val+j.val+2 ≤ 2*d ∧ i.val < a+d-2 ∧ j.val < a+d-2 from
    ⟨fun i j z => (this i j z).1,fun i j z => (this i j z).2⟩
  intro i j ne
  unfold sectionTri at ne
  split at ne
  next h =>
    obtain ⟨e,_,he⟩ := exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨b,_,hb⟩ := exists_ne_zero_of_sum_ne_zero he
    have bound := cap ⟨i.val,h.1⟩ ⟨j.val,h.2⟩ e b (fun z => hb (by rw [z,zero_mul,zero_mul]))
    dsimp at bound
    omega
  next => contradiction
variable (w : Rim (2*a+1) (2*d) → ℕ) (hw : Function.Injective w)

def localTournament (hw : Function.Injective w) (i : Fin (2*a+1)) : Tournament (Fin (2*d)) where
  adj p q := bit (ZMod 2) (arc (w (.inl i)) (w (.inr p)) (w (.inr q)))
  irrefl p := by
    have h : ¬ arc (w (.inl i)) (w (.inr p)) (w (.inr p)) := by unfold arc; omega
    simp [bit,h]
  complete p q ne :=
    arc_tour w hw (show Sum.inl i ≠ Sum.inr p by simp)
      (show Sum.inl i ≠ Sum.inr q by simp) (by simp [ne])

variable [CharP K 2]

lemma disk_response (t : Fin (2*d) → K) (i : Fin (2*a+1)) (f : Tri K (2*d)) (p q : ℕ) :
    EvenStage.response (localTournament w hw i) t (Tri.value f) p q =
    SixColumn.evenResponse t (fun x y => disk K w i x i y)
      (fun x y => Tri.value f (t x) (t y)) p q := by
  rw [response_eq]
  simp only [SixColumn.evenResponse,SixColumn.response,SixColumn.MM,SixColumn.M,mul_sum,sum_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases e : x = y
  · simp [e,CharTwo.add_self_eq_zero]
  rw [disk_row]
  simp only [e,false_or,Seven.entry,localTournament,bit]
  split <;> simp [tourEntry]

include hw in
theorem section_zero (hd : 0 < d) (hc : c ≤ 2*d) (u : Fin (2*a+1) → K) (t : Fin (2*d) → K)
    (hu : Function.Injective u) (ht : Function.Injective t) (ind : SixColumn.Independent t)
    (J : Extract.Box K c n) (cap : Caps a d J) (sy : Extract.Symm J)
    (off : OffRow u t (disk K w) J) (i : Fin (2*a+1)) (f g : Fin c) :
    Extract.at2 (J f g) (u i) (u i) = 0 := by
  obtain ⟨bounds,width⟩ := section_caps cap (u i)
  have z : sectionTri d J (u i) = 0 := by
    apply triangular (localTournament w hw i) hd ht ind (section_symm sy _) bounds width
    intro p q hp hq hpq
    rw [disk_response]
    simp_rw [← section_value hc]
    exact diag_cut u t _ J hu ht (disk_adj w hw) (disk_kill w) cap off i p q hpq
      (by omega) (by omega)
  have e := congrFun (congrFun z (Fin.castLE hc f)) (Fin.castLE hc g)
  simpa [sectionTri] using e
#print axioms section_zero
end
end Harborth.BasePaper.Spoke.Convex
