import Even47Products
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Limits
noncomputable section
variable {a d : ℕ} {D : B1 a d}

def halfSlot (ha : 0 < a) (f : Strips D) : Slot a d :=
  ∑ c : Level a d, (highC ha (f c).1 + highR ha (f c).2)

def polynomial (ha : 0 < a) (f : Domain D) : Slot a d :=
  (∑ z : Base a d, f.1 z • baseMon z) + (halfSlot ha f.2.1 + rev (halfSlot ha f.2.2))

theorem half_mem (ha : 0 < a) (f : Strips D) : halfSlot ha f ∈ W D ha := by
  unfold halfSlot
  apply Submodule.sum_mem
  intro c _
  exact Submodule.add_mem _ (Submodule.subset_span (Atom.colL c (f c).1))
    (Submodule.subset_span (Atom.rowL c (f c).2))

theorem poly_mem (ha : 0 < a) (f : Domain D) : polynomial ha f ∈ W D ha := by
  refine Submodule.add_mem _ (Submodule.sum_mem _ ?_) (Submodule.add_mem _
    (half_mem ha _) (reverse_W (half_mem ha _)))
  intro z _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Atom.box z))

theorem side_value (ha : 0 < a) (f : Strips D)
    {p r : A a} {i q : A d} (hp : p ≠ r) (hi : i ≠ q) :
    side D ((p,i),(r,q)) f = halfSlot ha f i p q r := by
  have ns : s (d:=d) p + s r ≠ 0 := by rw [Ne,CharTwo.add_eq_zero,s_injective.eq_iff]; exact hp
  have nu : u (a:=a) i + u q ≠ 0 := by rw [Ne,CharTwo.add_eq_zero,u_injective.eq_iff]; exact hi
  simp only [side,halfSlot,LinearMap.sum_apply,Finset.sum_apply,Pi.add_apply,
    LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    LinearMap.fst_apply,LinearMap.snd_apply,Submodule.subtype_apply,smul_eq_mul]
  apply sum_congr rfl
  intro c _
  change _ * gridValue (f c).1.val _ _ _ + _ * gridValue (f c).2.val _ _ _ = _
  rw [col_grid ha,row_grid ha]
  simp only [highC,highR,← mul_assoc,div_mul_cancel₀ _ ns,div_mul_cancel₀ _ nu]

theorem value_poly (ha : 0 < a) (f : Domain D)
    {p r : A a} {i q : A d} (hp : p ≠ r) (hi : i ≠ q) :
    value D ((p,i),(r,q)) f = polynomial ha f i p q r := by
  change basic ((p,i),(r,q)) f.1 +
    (side D ((p,i),(r,q)) f.2.1 + side D ((r,q),(p,i)) f.2.2) = _
  rw [side_value ha _ hp hi,side_value ha _ hp.symm hi.symm]
  apply congrArg (· + (halfSlot ha f.2.1 i p q r + halfSlot ha f.2.2 q r i p))
  simp only [basic,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,Finset.sum_apply,Pi.smul_apply,baseMon]
  exact sum_congr rfl fun _ _ => by ring

#print axioms value_poly
end
end Harborth.Even47.Ordered
