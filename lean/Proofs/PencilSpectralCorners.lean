import PencilSpectralPaths
namespace Harborth.BasePaper.Pencil.Spectrum
open Harborth.Upper Harborth.Ribbon
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a b c : ℕ}
  (D : Drawing a b c)

lemma binary (K : Type) [Field K] [CharP K 2] (p : Ribbon.Point) (l : List Segment) :
    potB K p l = 0 ∨ potB K p l = 1 := by
  induction l with
  | nil => simp [potB]
  | cons s l h =>
    change Segment.below K p s + potB K p l = 0 ∨ Segment.below K p s + potB K p l = 1
    rcases h with h|h <;> unfold Segment.below <;> split <;> simp [h,CharTwo.add_self_eq_zero]

def rays (K : Type) [Field K] : Cut a b c :=
  fun v => (Finset.univ.filter (fun e => potB K (D.pos v) (D.pathOf e) = 1)).toList

def before (v : Vertex a b c) (d : E a b c) (f : E a b c → K) :=
  ∑ e, if ordered D v e d then f e else 0

lemma rays_sum (v : Vertex a b c) (f : E a b c → K) :
    ((rays D K v).map f).sum = ∑ e, f e * potB K (D.pos v) (D.pathOf e) := by
  rw [rays,Finset.sum_map_toList,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  rcases binary K (D.pos v) (D.pathOf e) with r|r <;> simp [r]

lemma flux (d : E a b c) (f : E a b c → K) (hf : cycle PL.first PL.lastV f) :
    (∑ e, f e * D.matrix K e d) =
      ((rays D K (ends d).1).map f).sum + ((rays D K (ends d).2).map f).sum := by
  rw [rays_sum,rays_sum]
  have ht := annihilate hf (fun v => potA K (D.pos v) (D.pathOf d))
  have eq (e) : D.matrix K e d =
      (potA K (D.pos (PL.first e)) (D.pathOf d) + potA K (D.pos (PL.lastV e)) (D.pathOf d)) +
      (potB K (D.pos (ends d).1) (D.pathOf e) + potB K (D.pos (ends d).2) (D.pathOf e)) :=
    telescopeBoth K (D.path _ _ (edge_color e)) (D.path _ _ (edge_color d))
  simp_rw [eq]
  rw [← Finset.sum_add_distrib]
  simp only [← mul_add]
  conv => lhs; arg 2; ext e; rw [mul_add]
  rw [Finset.sum_add_distrib,ht,zero_add]

lemma local_flux (d : E a b c) (f : E a b c → K) (hd : f d = 0)
    (hx : ∀ e, Meet D e d → f e = 0) :
    (∑ e, f e * D.matrix K e d) = before D (ends d).1 d f + before D (ends d).2 d f := by
  rw [before,before,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have nd : (ends d).1 ≠ (ends d).2 := fun eq => edge_color d (congrArg color eq)
  have i : incident (ends d).1 d := .inl rfl
  have j : incident (ends d).2 d := .inr rfl
  by_cases h : e = d
  · subst e; simp [hd]
  by_cases p : incident (ends d).1 e
  · have q : ¬incident (ends d).2 e := fun q => h (unique_edge p i q j nd)
    rw [star_order D p i h]
    simp [ordered,p,i,q,mul_ite]
  by_cases q : incident (ends d).2 e
  · rw [star_order D q j h]
    simp [ordered,p,j,q,mul_ite]
  have sep : Separate e d := by unfold incident at p q; unfold Separate; grind
  rw [D.matrix_free sep]
  by_cases nz : Meet D e d
  · simp [hx _ nz]
  have nz' : number (D.pathOf e) (D.pathOf d) = 0 := Nat.eq_zero_of_not_pos (fun h => nz ⟨sep,h⟩)
  simp [TripArc.Stars.wt,sep,nz',ordered,p,q]

theorem ends_agree (d : E a b c) (f : E a b c → K) (hf : cycle PL.first PL.lastV f) (hd : f d = 0)
    (hx : ∀ e, Meet D e d → f e = 0) :
    ((rays D K (ends d).1).map f).sum + before D (ends d).1 d f =
    ((rays D K (ends d).2).map f).sum + before D (ends d).2 d f := by
  have ht := (flux D d f hf).symm.trans (local_flux D d f hd hx)
  apply sub_eq_zero.mp
  rw [CharTwo.sub_eq_add,add_add_add_comm,ht,CharTwo.add_self_eq_zero]

def corner (K : Type) [Field K] (v : Vertex a b c) (d : E a b c) : Path a b c :=
  (Finset.univ.filter (fun e => ordered D v e d)).toList ++ rays D K v

theorem corner_fit (K : Type) [Field K] [CharP K 2] (v : Vertex a b c) (d : E a b c)
    (hd : incident v d) : Fit D K (rays D K) d (corner D K v d) := by
  intro w hw f hf h0 hx
  have eq : ((corner D K v d).map f).sum = ((rays D K v).map f).sum + before D v d f := by
    rw [corner,List.map_append,List.sum_append,Finset.sum_map_toList,Finset.sum_filter,add_comm]
    rfl
  rw [eq]
  rcases hd with rfl|rfl <;> rcases hw with rfl|rfl
  · rfl
  · exact ends_agree D d f hf h0 hx
  · exact (ends_agree D d f hf h0 hx).symm
  · rfl

#print axioms corner_fit
end
end Harborth.BasePaper.Pencil.Spectrum
