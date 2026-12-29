import NineMatchGauge

/-! Nine-node local lemma, combinatorial part of §8. Split a linked edge
through a label outside six prescribed sources. This proves the source
case without a maximum matching and transfers a shared omission from a
single three-edge matching to all linked edges. -/
namespace Harborth.EvenStage.Nine
open Finset
namespace Matching
variable {ι : Type} {M : ι → Mask} {O : Finset Ix} {a b : Ix}

lemma trans_bits (a b c d e f : Bool)
    (x : (a ^^ c) = (d ^^ f)) (y : (b ^^ c) = (e ^^ f)) :
    (a ^^ b) = (d ^^ e) := by decide +revert

lemma split_edge (h : Edge M O a b) (T : Finset Ix) (small : T.card ≤ 6) :
    ∃ z, z ∉ T ∧ (Edge M O a z ∨ Edge M O b z) := by
  obtain ⟨_,k,j,l,hj,hl,aj,bj,al,bl,ne⟩ := h
  obtain ⟨z,hz⟩ := fresh (T:=insert j (insert l T)) (by
    have := card_insert_le j (insert l T)
    have := card_insert_le l T
    omega)
  simp only [mem_insert,not_or] at hz
  have jz := Ne.symm hz.1
  have lz := Ne.symm hz.2.1
  refine ⟨z,hz.2.2,?_⟩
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

variable {ι : Type} {M : ι → Mask} {O : Finset Ix}

def Two (M : ι → Mask) (O : Finset Ix) : Prop :=
  ∃ a b c d, Edge M O a b ∧ Edge M O c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d

lemma four (a b c d : Ix) : ({a,b,c,d} : Finset Ix).card ≤ 4 := by
  have := card_insert_le a ({b,c,d} : Finset Ix)
  have := card_insert_le b ({c,d} : Finset Ix)
  have := card_insert_le c ({d} : Finset Ix)
  rw [card_singleton] at this
  omega

theorem affine (ho : O.card ≤ 1) (no : ¬ Two M O) : ∃ i, ∀ k, Gauge (M k) {i} O := by
  by_cases star : ∃ i, ∀ a b, a ≠ i → b ≠ i → ¬ Edge M O a b
  · obtain ⟨i,h⟩ := star
    exact ⟨i,gauge (by omega) (by simp) (by simpa using h)⟩
  push Not at star
  apply False.elim
  apply no
  obtain ⟨x,y,_,_,e⟩ := star 0
  obtain ⟨a,b,ax,bx,f⟩ := star x
  obtain ⟨c,d,cy,dy,g⟩ := star y
  obtain ⟨z,hz,h⟩ := split_edge e {a,b,c,d} ((four ..).trans (by decide))
  simp only [mem_insert,mem_singleton,not_or] at hz
  rcases h with h|h
  · exact ⟨x,z,a,b,h,f,ax.symm,bx.symm,hz.1,hz.2.1⟩
  · exact ⟨y,z,c,d,h,g,cy.symm,dy.symm,hz.2.2.1,hz.2.2.2⟩

#print axioms affine
end Harborth.EvenStage.Nine
