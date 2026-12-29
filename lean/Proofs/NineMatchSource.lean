import NineMatchAffine

/-! Nine nodes, d = 2. The four endpoints of a maximum two-pair
matching cover the links. Each active endpoint has a partner outside
that cover after two further labels have been excluded. -/
namespace Harborth.EvenStage.Nine
open Finset Matching
variable {ι : Type} {M : ι → Mask} {O T : Finset Ix}

def Apart (a b c d : Ix) := a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d

structure Triple (M : ι → Mask) (O : Finset Ix) (a b c d e f : Ix) : Prop where
  one : Edge M O a b
  two : Edge M O c d
  three : Edge M O e f
  h12 : Apart a b c d
  h13 : Apart a b e f
  h23 : Apart c d e f

def Three (M : ι → Mask) (O : Finset Ix) := ∃ a b c d e f, Triple M O a b c d e f

namespace Matching

def Active (M : ι → Mask) (O T : Finset Ix) (a : Ix) :=
  ∃ z, z ∉ T ∧ Edge M O a z

lemma cover (no : ¬ Three M O) (two : Two M O) :
    ∃ T : Finset Ix, T.card ≤ 4 ∧ ∀ x y, x ∉ T → y ∉ T → ¬ Edge M O x y := by
  obtain ⟨a,b,c,d,ab,cd,p⟩ := two
  refine ⟨{a,b,c,d},four ..,?_⟩
  intro x y hx hy e
  simp only [mem_insert,mem_singleton,not_or] at hx hy
  exact no ⟨x,y,a,b,c,d,e,ab,cd,⟨hx.1,hx.2.1,hy.1,hy.2.1⟩,
    ⟨hx.2.2.1,hx.2.2.2,hy.2.2.1,hy.2.2.2⟩,p⟩

lemma active_pair (size : T.card ≤ 4)
    (free : ∀ x y, x ∉ T → y ∉ T → ¬ Edge M O x y) {a : Ix}
    (act : Active M O T a) (u v : Ix) :
    ∃ z, z ∉ T ∧ z ≠ u ∧ z ≠ v ∧ Edge M O a z := by
  obtain ⟨x,hx,e⟩ := act
  obtain ⟨z,hz,h⟩ := split_edge e (insert u (insert v T)) (by
    have := card_insert_le u (insert v T)
    have := card_insert_le v T
    omega)
  simp only [mem_insert,not_or] at hz
  exact ⟨z,hz.2.2,hz.1,hz.2.1,h.resolve_right (free _ _ hx hz.2.2)⟩

lemma active_small (size : T.card ≤ 4)
    (free : ∀ x y, x ∉ T → y ∉ T → ¬ Edge M O x y) (no : ¬ Three M O)
    {S : Finset Ix} (h : ∀ x ∈ S, Active M O T x) : S.card ≤ 2 := by
  have mem (x) (hx : x ∈ S) : x ∈ T := by
    obtain ⟨z,hz,e⟩ := h x hx
    exact of_not_not fun miss => free _ _ miss hz e
  by_contra! big
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨b,hb⟩ := card_pos.mp (by rw [card_erase_of_mem ha]; omega : 0 < (S.erase a).card)
  obtain ⟨c,hc⟩ := card_pos.mp (by
    rw [card_erase_of_mem hb,card_erase_of_mem ha]; omega : 0 < ((S.erase a).erase b).card)
  simp only [mem_erase] at hb hc
  obtain ⟨x,hx,_,_,ax⟩ := active_pair size free (h a ha) a a
  obtain ⟨y,hy,yx,_,by'⟩ := active_pair size free (h b hb.2) x x
  obtain ⟨z,hz,zx,zy,cz⟩ := active_pair size free (h c hc.2.2) x y
  have ne {i j} (hi : i ∈ S) (hj : j ∉ T) : i ≠ j := fun e => hj (e ▸ mem i hi)
  exact no ⟨a,x,b,y,c,z,ax,by',cz,
    ⟨hb.1.symm,ne ha hy,(ne hb.2 hx).symm,yx.symm⟩,
    ⟨hc.2.1.symm,ne ha hz,(ne hc.2.2 hx).symm,zx.symm⟩,
    ⟨hc.1.symm,ne hb.2 hz,(ne hc.2.2 hy).symm,zy.symm⟩⟩

theorem source (ho : O.card ≤ 1) (no : ¬ Three M O) :
    ∃ S : Finset Ix, S.card ≤ 2 ∧ ∀ k, Gauge (M k) S O := by
  classical
  by_cases two : Two M O
  · obtain ⟨T,size,free⟩ := cover no two
    let S := univ.filter (Active M O T)
    have small : S.card ≤ 2 := active_small size free no (fun _ h => (mem_filter.mp h).2)
    refine ⟨S,small,gauge (by omega) small ?_⟩
    intro a b ha hb e
    obtain ⟨z,hz,u|v⟩ := split_edge e T (by omega)
    · exact ha (mem_filter.mpr ⟨mem_univ _,z,hz,u⟩)
    · exact hb (mem_filter.mpr ⟨mem_univ _,z,hz,v⟩)
  obtain ⟨a,h⟩ := affine ho two
  exact ⟨{a},by simp,h⟩

#print axioms source
end Matching
end Harborth.EvenStage.Nine
