import EightMatchGauge

/-! Eight-node local lemma, combinatorial part of §8. Split a linked edge
through a label outside four prescribed sources. This proves the source
case without a maximum matching and transfers a shared omission from a
single two-edge matching to all linked edges. -/
namespace Harborth.EvenStage.Eight
open Finset
namespace Matching
variable {ι : Type} {M : ι → Mask} {O : Finset Ix} {a b : Ix}

lemma trans_bits (a b c d e f : Bool)
    (x : (a ^^ c) = (d ^^ f)) (y : (b ^^ c) = (e ^^ f)) :
    (a ^^ b) = (d ^^ e) := by decide +revert

lemma split_edge (h : Edge M O a b) (u v r s : Ix) :
    ∃ z, z ≠ u ∧ z ≠ v ∧ z ≠ r ∧ z ≠ s ∧ (Edge M O a z ∨ Edge M O b z) := by
  obtain ⟨_,k,j,l,hj,hl,aj,bj,al,bl,ne⟩ := h
  have small : (insert u (insert v ({r,s} : Finset Ix))).card ≤ 4 := by
    have := card_insert_le u (insert v ({r,s} : Finset Ix))
    have := card_insert_le v ({r,s} : Finset Ix)
    have := card_insert_le r ({s} : Finset Ix)
    rw [card_singleton] at this
    omega
  obtain ⟨z,hz,jz,lz,_⟩ := fresh3 small j l l
  simp only [mem_insert,mem_singleton,not_or] at hz
  refine ⟨z,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2,?_⟩
  by_contra! bad
  exact ne (trans_bits _ _ _ _ _ _ (equal bad.1 k hj hl aj jz.symm al lz.symm)
    (equal bad.2 k hj hl bj jz.symm bl lz.symm))

lemma unique (ho : O.card ≤ 1) (h : Edge M O a b) {t u : Ix}
    (e : ¬ Edge M (insert t O) a b) (f : ¬ Edge M (insert u O) a b) :
    t = u := by
  by_contra tu
  obtain ⟨_,k,j,l,hj,hl,aj,bj,al,bl,ne⟩ := h
  obtain ⟨z,hz,az,bz,tz⟩ := fresh3 (O:=insert u O)
    (by have := card_insert_le u O; omega) a b t
  have hzt : z ∉ insert t O := by simp [tz.symm,(show z ∉ O from fun h => hz (mem_insert_of_mem h))]
  have eq (i) (hi : i ∉ O) (ai : a ≠ i) (bi : b ≠ i) :
      (M k a i ^^ M k b i) = (M k a z ^^ M k b z) := by
    by_cases it : i = t
    · exact equal f k (by simp [it, tu, it ▸ hi]) hz ai bi az bz
    · exact equal e k (by simp [it, hi]) hzt ai bi az bz
  exact ne ((eq j hj aj bj).trans (eq l hl al bl).symm)

lemma mono {t : Ix} (h : Edge M (insert t O) a b) : Edge M O a b := by
  obtain ⟨ab,k,j,l,hj,hl,r⟩ := h
  exact ⟨ab,k,j,l,(fun h => hj (mem_insert_of_mem h)),(fun h => hl (mem_insert_of_mem h)),r⟩

end Matching
open Matching

theorem match_array {ι : Type} (M : ι → Mask) (O : Finset Ix) (ho : O.card ≤ 1)
    (cmp : ∀ a b c d, Edge M O a b → Edge M O c d →
      a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      ∃ j, ¬ Edge M (insert j O) a b ∧ ¬ Edge M (insert j O) c d) :
    (∃ i, ∀ k, Gauge (M k) {i} O) ∨ (∃ j, ∀ k, Gauge (M k) ∅ (insert j O)) := by
  by_cases star : ∃ i, ∀ a b, a ≠ i → b ≠ i → ¬ Edge M O a b
  · obtain ⟨i,h⟩ := star
    exact .inl ⟨i,gauge (by omega) (by simp) (by simpa using h)⟩
  push Not at star
  have matching : ∃ a b c d, Edge M O a b ∧ Edge M O c d ∧
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    obtain ⟨x,y,_,_,e⟩ := star 0
    obtain ⟨a,b,ax,bx,f⟩ := star x
    obtain ⟨c,d,cy,dy,g⟩ := star y
    obtain ⟨z,za,zb,zc,zd,h|h⟩ := split_edge e a b c d
    · exact ⟨x,z,a,b,h,f,ax.symm,bx.symm,za,zb⟩
    · exact ⟨y,z,c,d,h,g,cy.symm,dy.symm,zc,zd⟩
  obtain ⟨a,b,c,d,f,g,ac,ad,bc,bd⟩ := matching
  obtain ⟨t,s,u⟩ := cmp _ _ _ _ f g ac ad bc bd
  have killed (x y : Ix) (ya : y ≠ a) (yb : y ≠ b) (yc : y ≠ c) (yd : y ≠ d) :
      ¬ Edge M (insert t O) x y := by
    intro e
    by_cases p : x ≠ a ∧ x ≠ b
    · obtain ⟨j,z,w⟩ := cmp _ _ _ _ (Matching.mono e) f p.1 p.2 ya yb
      rw [Matching.unique ho f s w] at e
      exact z e
    push Not at p
    have h : x = a ∨ x = b := or_iff_not_imp_left.mpr p
    obtain ⟨j,z,w⟩ := cmp _ _ _ _ (Matching.mono e) g
      (by rcases h with rfl|rfl <;> assumption) (by rcases h with rfl|rfl <;> assumption) yc yd
    rw [Matching.unique ho g u w] at e
    exact z e
  refine .inr ⟨t,gauge (by have := card_insert_le t O; omega) (by simp) ?_⟩
  intro x y _ _ e
  obtain ⟨z,za,zb,zc,zd,h|h⟩ := split_edge e a b c d
  · exact killed _ _ za zb zc zd h
  · exact killed _ _ za zb zc zd h

#print axioms match_array
end Harborth.EvenStage.Eight
