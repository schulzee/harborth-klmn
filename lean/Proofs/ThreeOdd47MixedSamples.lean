import ThreeOdd47MixedValues

namespace Harborth.ThreeOdd47.Mixed
open Finset Polynomial Module Harborth.EvenStage.Positive.Filtration
open Harborth.BasePaper.Pencil (starC)
open Harborth.Upper (Separate)
open Harborth.Even47 (weight)
open Harborth.TwoEven47 (mix hit)
open scoped Classical
noncomputable section
variable {a h n : ℕ} {Z : Type} [Field Z] (φ : K a h →+* Z)
variable (B : B1 a h n) (u : Fin n → Z)
abbrev Places (a h n : ℕ) := Fin n × O a × O h × T a h

def marks := univ.filter fun z : Places a h n =>
  z.2.2.2 ≠ .inl z.2.1 ∧ z.2.2.2 ≠ .inr z.2.2.1 ∧
    B.bit (.inl (z.2.1,z.2.2.1)) (starC z.1 z.2.2.2) = 1

theorem sep (p : O a) (q : O h) (c : Fin n) (r : T a h) :
    Separate (.inl (p,q)) (starC c r) ↔ r ≠ .inl p ∧ r ≠ .inr q := by
  cases r <;> simp [Separate,starC,Upper.ends,ne_comm]

theorem marks_card : ((marks B).card:ℤ) = mix B (ix a h) := by
  simp only [marks,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,
    Fintype.sum_prod_type,mix,hit,TwoEven47.edge,sep,and_assoc]
  conv_rhs =>
    enter [2,p,2,q]
    rw [sum_comm]
  conv_rhs =>
    enter [2,p]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [← (ix a h).sum_comp]

variable {l m : ℕ}
def samples : Coef l m a h (Polynomial Z) →ₗ[Z] (↥(marks B) → Z) where
  toFun f z := value φ (ev (u z.val.1) f) z.val.2.1 z.val.2.2.1 z.val.2.2.2
  map_add' f g := by
    funext z
    simp only [map_add,value,Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' c f := by
    funext z
    simp only [map_smul,value,Pi.smul_apply,smul_eq_mul,mul_sum,RingHom.id_apply,← mul_assoc]

theorem ker_samples (f : Coef l m a h (Polynomial Z)) :
    f ∈ LinearMap.ker (samples φ B u) ↔ ∀ c, ev (u c) f ∈ supported φ B c l m := by
  rw [LinearMap.mem_ker,funext_iff]
  constructor
  · intro h c p q r hp hq he
    exact h ⟨(c,p,q,r),mem_filter.mpr ⟨mem_univ _,hp,hq,he⟩⟩
  · rintro h ⟨⟨c,p,q,r⟩,hz⟩
    obtain ⟨hp,hq,he⟩ := (mem_filter.mp hz).2
    exact h c p q r hp hq he

theorem kernels (W : Submodule Z (Coef l m a h Z)) (t : ℕ) :
    (finrank Z (LinearMap.ker ((samples φ B u).domRestrict (space u (fun _ => W) t))):ℤ) =
    D u (fun c => supported φ B c l m ⊓ W) t := by
  let S := space u (fun _ => W) t
  have eq : (LinearMap.ker ((samples φ B u).domRestrict S)).map S.subtype =
      space u (fun c => supported φ B c l m ⊓ W) t := by
    apply Submodule.ext
    intro f
    constructor
    · rintro ⟨p,hp,rfl⟩
      have z := (ker_samples φ B u p.val).mp hp
      exact mem_space.mpr ⟨(mem_space.mp p.property).1,fun c => ⟨z c,(mem_space.mp p.property).2 c⟩⟩
    · intro hf
      obtain ⟨b,z⟩ := mem_space.mp hf
      have r : f ∈ S := mem_space.mpr ⟨b,fun c => (z c).2⟩
      exact ⟨⟨f,r⟩,(ker_samples φ B u f).mpr (fun c => (z c).1),rfl⟩
  rw [D,← eq,Submodule.finrank_map_subtype_eq]

def scale (z : Places a h n) :=
  weight u z.1 * φ (weight (x (h:=h)) z.2.1 * weight (y (a:=a)) z.2.2.1 * weight lam z.2.2.2)

theorem scale_ne [CharP Z 2] (hu : Function.Injective u) (z : Places a h n) :
    scale φ u z ≠ 0 := by
  unfold scale
  apply mul_ne_zero (Even47.Ordered.weight_nonzero hu _)
  exact (map_ne_zero_iff φ φ.injective).mpr
    (mul_ne_zero (mul_ne_zero (Even47.Ordered.weight_nonzero xin _)
      (Even47.Ordered.weight_nonzero yin _)) (Even47.Ordered.weight_nonzero lin _))

#print axioms marks_card
#print axioms kernels
#print axioms scale_ne
end
end Harborth.ThreeOdd47.Mixed
