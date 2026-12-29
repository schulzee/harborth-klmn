import SevenMomentDefs
namespace Harborth.BasePaper.Spoke.SevenMoment
open Harborth.BasePaper.Pencil Harborth.ParallelSmallOdd Harborth.Paper1 Coupled NoPole Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {d h n : ℕ}

open Harborth.Ribbon
lemma fill_sum (k : Row) (b : Col d) (v : Row ⊕ Col d → K) (f : Pt d → K) :
    (∑ p : Pt d, fill k b v p * f p) =
      (∑ i, v (.inl i) * f (i,b)) + (∑ j, v (.inr j) * f (k,j)) +
      (∑ j, v (.inr j)) * f (k,b) := by
  simp only [Fintype.sum_prod_type,fill,LinearMap.coe_mk,AddHom.coe_mk,
    add_mul,ite_mul,zero_mul,sum_add_distrib]
  simp [sum_add_distrib,add_assoc]

variable [CharP K 2] (G : Grid K 7 (2*d))

lemma spokes (p : Index 3 d h) (e : ℕ) (he : e ≤ d) :
    (∑ j, G.spoke (e+2) p.j (.inr j)) = ∑ i, G.spoke (e+2) p.j (.inl i) := by
  have z := Pencil.moment _ G.distinct (e+2+p.j) (by have := p.hj; simp; omega)
  rw [Fintype.sum_sum_type,← CharTwo.sub_eq_add,sub_eq_zero] at z
  simpa only [Grid.spoke,Grid.w,pow_add,mul_assoc] using z.symm

lemma terminal_sum (k : Row) (b : Col d) (p : Index 3 d h) (e : ℕ) (he : e ≤ d)
    (f : Pt d → K) :
    (∑ x, fill k b (G.spoke (e+2) p.j) x * f x) =
    (∑ i, G.spoke (e+2) p.j (.inl i) * (f (i,b)+f (k,b))) +
      ∑ j, G.spoke (e+2) p.j (.inr j) * f (k,j) := by
  rw [fill_sum,spokes G p e he,sum_mul]
  simp only [mul_add,sum_add_distrib]; abel
omit [CharP K 2] in
lemma fixed (D : TripArc.Stars 7 (2*d) n) (φ : K →+* Fr K) (r i t j) :
    φ (ribbon D K r i t j) = cst K (ribbon D K r i t j) := by
  simp only [ribbon,TripArc.Stars.matrix,interaction,map_list_sum,List.map_map,Function.comp_def,
    Segment.score,Segment.above,Segment.below,map_add,apply_ite φ,apply_ite (cst K),map_one,map_zero]

variable (G : Grid K 7 (2*d)) (D : TripArc.Stars 7 (2*d) (2*h+1))
  (U : MatrixU K 3 d h)

def termTable (e f g : ℕ) (y : Pt d) (v : Row ⊕ Col d) :=
  (den G.w v)⁻¹ * G.w v ^ (e+2) * (den G.s y.1)⁻¹ * (den G.t y.2)⁻¹ *
    G.t y.2 ^ f * G.s y.1 ^ g * highest U 2 (G.w v) (G.t y.2) (G.s y.1)

omit [CharP K 2] in
lemma terminal_eq (e f g : ℕ) :
    termTable G U e f g =
      ∑ p, ∑ q, if p.k+2 = h then U p q •
        (fun (y : Pt d) v => G.spoke (e+2) p.j v * coupled G q f g 2 y.1 y.2) else 0 := by
  funext y v
  simp only [termTable,highest,mul_sum,Finset.sum_apply]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  split
  · simp only [Pi.smul_apply,smul_eq_mul,Grid.spoke,coupled,Grid.base,div_eq_mul_inv,← inv_pow]
    ring
  · simp

def testT (R : R7 K d) (k : Row) (b : Col d) (w : Pt d → Row ⊕ Col d → K) :=
  ∑ y, ((∑ i, w y (.inl i) * (R i b y.1 y.2 + R k b y.1 y.2)) +
    ∑ j, w y (.inr j) * R k j y.1 y.2)

omit [CharP K 2] in
lemma shuffle {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → K) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm

theorem terminal (ho : Terminal (a:=3) G D U 2)
    (vert : ∀ i j k, highest U 2 (G.s j) (G.t k) (G.s i) = 0)
    (k : Row) (b : Col d) (e f g : ℕ) (he : e ≤ d) (hf : f ≤ d+1) (hg : g ≤ 5) :
    (∑ y : Pt d, ∑ j, termTable G U e f g y (.inr j) * ribbon D K k j y.1 y.2) = 0 := by
  have vz (y : Pt d) (i) : termTable G U e f g y (.inl i) = 0 := by
    simp [termTable,Grid.w,vert]
  suffices testT (ribbon D K) k b (termTable G U e f g) = 0 by
    simpa [testT,vz] using this
  rw [← ho k b (e+2) f g (by omega) (by omega) (by omega),terminal_eq,testT]
  simp only [Finset.sum_apply,sum_mul]
  simp_rw [show ∀ (α : Type) [Fintype α] (F : α → Index 3 d h → Index 3 d h → K),
    (∑ i, ∑ p, ∑ q, F i p q) = ∑ p, ∑ q, ∑ i, F i p q from fun _ _ => shuffle]
  simp only [← sum_add_distrib]
  rw [shuffle]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  split
  · rw [sum_comm (f:=fun (x : Cell 3 d) y => fill k b (G.spoke (e+2) p.j) x *
      coupled G q f g 2 y.1 y.2 * D.matrix K (.inl x) (.inl y)),mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [mul_assoc,terminal_sum G k b p e he,Pi.smul_apply,smul_eq_mul,ribbon,
      mul_add,mul_sum,sum_add_distrib,Prod.mk.eta]
  · simp


end
end Harborth.BasePaper.Spoke.SevenMoment
