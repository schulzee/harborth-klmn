import PencilSpectralCorners
namespace Harborth.BasePaper.Pencil.Spectrum
open Harborth.Upper Harborth.Ribbon
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a b c : ℕ}
  (D : Drawing a b c)

structure Admissible (d : E a b c) (f : E a b c → K) : Prop where
  cyc : cycle PL.first PL.lastV f
  zero : f d = 0
  skip : ∀ e, Meet D e d → f e = 0

def Integral (d : E a b c) (f : E a b c → K) :=
  ((rays D K (ends d).1).map f).sum + before D (ends d).1 d f

lemma same (d : E a b c) (f : E a b c → K) (h : Admissible D d f) (v) (hd : incident v d) :
    Integral D d f = ((rays D K v).map f).sum + before D v d f := by
  rcases hd with rfl|rfl
  · rfl
  exact ends_agree D _ _ h.cyc h.zero h.skip

lemma route {I R : Type} [LinearOrder R] (key : I → R) (edge : I → E a b c)
    (p : Path a b c) (hp : Clear D K (rays D K) p)
    (t : Finset I)
    (ht : ∀ i ∈ t, ∀ f : E a b c → K, Admissible D (edge i) f →
       (∑ j ∈ t, if key j < key i then f (edge j) else 0) + (p.map f).sum = Integral D (edge i) f)
    (tie : ∀ i ∈ t, ∀ j ∈ t, key j = key i →
      ∀ f : E a b c → K, Admissible D (edge i) f → f (edge j) = 0)
    :
    ∃ q : Path a b c, Clear D K (rays D K) q ∧
      ∀ f : E a b c → K, (q.map f).sum = (∑ j ∈ t, f (edge j)) + (p.map f).sum := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases h : t.Nonempty
    · obtain ⟨i,hi,top⟩ := t.exists_max_image key h
      obtain ⟨q,hq,hval⟩ := ih (t.erase i) (Finset.erase_ssubset hi) (by
        intro j hj f hf
        have hj' := Finset.mem_of_mem_erase hj
        have e := ht j hj' f hf
        rw [← Finset.add_sum_erase _ _ hi,if_neg (not_lt_of_ge (top j hj')),zero_add] at e
        exact e) (fun j hj k hk => tie j (Finset.mem_of_mem_erase hj) k (Finset.mem_of_mem_erase hk))
      refine ⟨edge i :: q,.cons ?_ hq,?_⟩
      · intro v hd f hc h0 hs
        have hf : Admissible D (edge i) f := ⟨hc,h0,hs⟩
        change _ = _ + before D v (edge i) f
        rw [hval,← same D _ _ hf v hd,← ht _ hi _ hf]
        congr 1
        rw [← Finset.add_sum_erase _ _ hi]
        simp only [lt_self_iff_false,if_false,zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_of_mem_erase hj
        rcases (top j hj').lt_or_eq with he|he
        · rw [if_pos he]
        · rw [tie _ hi _ hj' he _ hf,ite_self]
      · intro f
        simp only [List.map_cons,List.sum_cons,hval]
        rw [← add_assoc,Finset.add_sum_erase _ (fun j => f (edge j)) hi]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨p,hp,fun _ => by simp⟩

def Reach (K : Type) [Field K] (v : Vertex a b c) : Prop :=
  ∃ p : Path a b c, Clear D K (rays D K) p ∧
    ∀ f : E a b c → K, (p.map f).sum = ((rays D K v).map f).sum

lemma accessible (d : E a b c) (v) (hd : incident v d) (hv : Reach D K v) :
    ∃ p, Clear D K (rays D K) p ∧ Fit D K (rays D K) d p := by
  obtain ⟨p,hp,he⟩ := hv
  let t := Finset.univ.filter (fun e => ordered D v e d)
  let k e := D.order v (other v e)
  have mem {e} (h : e ∈ t) : ordered D v e d := (Finset.mem_filter.mp h).2
  obtain ⟨q,hq,hval⟩ := route D k id p hp t (by
    intro e he' f hf
    have ord := mem he'
    simp only [id_eq] at hf ⊢
    rw [same D e f hf _ ord.1,he,add_comm]
    congr 1
    unfold t
    rw [before,Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases o : ordered D v j e
    · have h : ordered D v j d := ⟨o.1,hd,o.2.2.trans ord.2.2⟩
      rw [if_pos h,if_pos o,if_pos (show k j < k e from o.2.2)]
    · rw [if_neg o]
      split
      · rename_i hj
        exact if_neg (fun l => o ⟨hj.1,ord.1,l⟩)
      · rfl) (by
    intro e he' j hj eq f hf
    have h1 := (mem he').1
    have h2 := (mem hj).1
    obtain ⟨ie,ce⟩ := other_incident h1
    obtain ⟨ij,cj⟩ := other_incident h2
    have jj : other v j = other v e := by
      by_contra ne
      exact D.distinct _ _ _ cj ce ne eq
    rw [jj] at ij
    rw [show j = e from unique_edge h2 h1 ij ie (fun h => ce (congrArg color h))]
    exact hf.zero)
  refine ⟨q,hq,?_⟩
  intro w hw f hc h0 hs
  have hf : Admissible D d f := ⟨hc,h0,hs⟩
  change _ = _ + before D w d f
  rw [hval,he,add_comm,← same D d f hf _ hw,same D d f hf _ hd]
  unfold t
  rw [Finset.sum_filter]
  rfl

theorem paths_of_reach (h : ∀ v, Reach D K v) : Nonempty (Paths D K) := by
  choose p hp fit using fun d => accessible D d _ (.inl rfl) (h _)
  exact ⟨⟨rays D K,p,hp,fit⟩⟩

#print axioms paths_of_reach
end
end Harborth.BasePaper.Pencil.Spectrum
