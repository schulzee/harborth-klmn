import PencilSpectralRoute
import PencilSpectralContact

namespace Harborth.BasePaper.Pencil.Spectrum
open Harborth.Upper Harborth.Ribbon
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a b c : ℕ}
  (D : Drawing a b c)

abbrev Piece := Σ e : E a b c, Fin (D.pathOf e).length
def seg (i : Piece D) := (D.pathOf i.1).get i.2
def above (x y : ℝ) (i : Piece D) :=
  (seg D i).l < x ∧ x < (seg D i).r ∧ y < (seg D i).y x
def charge (x y : ℝ) (f : E a b c → K) :=
  ∑ e, f e * potB K (x,y) (D.pathOf e)

omit [CharP K 2] in
lemma charged (x y : ℝ) (f : E a b c → K) :
    charge D x y f = ∑ i : Piece D, if above D x y i then f i.1 else 0 := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold potB
  have lt := List.ofFn_get (D.pathOf e)
  conv => lhs; arg 2; arg 1; arg 2; rw [← lt]
  rw [List.map_ofFn,List.sum_ofFn]
  simp only [Finset.mul_sum,Segment.below,above,seg,mul_ite,mul_one,mul_zero,Function.comp_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1

def Generic (x : ℝ) := ∀ e, ∀ s ∈ D.pathOf e, x ≠ s.l ∧ x ≠ s.r

def Sweep (K : Type) [Field K] :=
  ∀ i : Piece D, ∀ x, Generic D x → (seg D i).l < x → x < (seg D i).r →
    ∀ f : E a b c → K, Admissible D i.1 f →
      charge D x ((seg D i).y x) f = Integral D i.1 f

def Ties :=
  ∀ i j : Piece D, ∀ p, interior (seg D i) p → interior (seg D j) p →
    j.1 = i.1 ∨ Meet D j.1 i.1

lemma generic_exists (s : Segment) : ∃ x, Generic D x ∧ s.l < x ∧ x < s.r := by
  let bad := Set.range (fun i => (seg D i).l) ∪ Set.range (fun i => (seg D i).r)
  have h : bad.Finite := (Set.finite_range _).union (Set.finite_range _)
  obtain ⟨x,hx,nx⟩ := (Set.Ioo_infinite s.lt).exists_notMem_finite h
  refine ⟨x,?_,hx⟩
  intro e t ht
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
  exact ⟨fun he => nx (.inl ⟨⟨e,i⟩,he.symm⟩),fun he => nx (.inr ⟨⟨e,i⟩,he.symm⟩)⟩

theorem reach_of_sweep (hs : Sweep D K) (ht : Ties D) (d : E a b c) :
    ∃ p, Clear D K (rays D K) p ∧ Fit D K (rays D K) d p := by
  obtain ⟨s,l,eq,_⟩ := front (D.path _ _ (edge_color d)) (D.inj.ne (fun he => edge_color d (congrArg color he)))
  have ne : D.pathOf d ≠ [] := by simp [TripArc.Stars.pathOf,eq]
  let b : Piece D := ⟨d,⟨0,List.length_pos_iff.mpr ne⟩⟩
  obtain ⟨x,hx,hl,hr⟩ := generic_exists D (seg D b)
  let y := (seg D b).y x
  let t := Finset.univ.filter (above D x y)
  let k (i : Piece D) := - (seg D i).y x
  have mem {i} (hi : i ∈ t) : above D x y i := (Finset.mem_filter.mp hi).2
  obtain ⟨p,hp,hval⟩ := route D k (fun i => i.1) [] (K:=K) .nil t (by
    intro i hi f hf
    rw [← hs i x hx (mem hi).1 (mem hi).2.1 f hf,charged]
    simp only [t,Finset.sum_filter,List.map_nil,List.sum_nil,add_zero,k,neg_lt_neg_iff]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : above D x ((seg D i).y x) j
    · have h' : above D x y j := ⟨h.1,h.2.1,(mem hi).2.2.trans h.2.2⟩
      rw [if_pos h',if_pos h.2.2,if_pos h]
    · rw [if_neg h]
      split
      · rename_i hj
        exact if_neg (fun l => h ⟨hj.1,hj.2.1,l⟩)
      · rfl) (by
    intro i hi j hj h f hf
    rcases ht i j (x,(seg D i).y x) ⟨(mem hi).1,(mem hi).2.1,rfl⟩
      ⟨(mem hj).1,(mem hj).2.1,neg_inj.mp h⟩ with eq|nz
    · rw [eq,hf.zero]
    · exact hf.skip j.1 nz)
  refine ⟨p,hp,?_⟩
  intro w hw f hc h0 hskip
  have hf : Admissible D d f := ⟨hc,h0,hskip⟩
  refine Eq.trans ?_ (same D d f hf w hw)
  rw [hval]
  refine Eq.trans ?_ (hs b x hx hl hr f hf)
  simp only [t,Finset.sum_filter,List.map_nil,List.sum_nil,add_zero,charged,y]

theorem paths_of_sweep (hs : Sweep D K) (ht : Ties D) : Nonempty (Paths D K) := by
  choose p hp fit using reach_of_sweep D hs ht
  exact ⟨⟨rays D K,p,hp,fit⟩⟩
#print axioms paths_of_sweep
end
end Harborth.BasePaper.Pencil.Spectrum
