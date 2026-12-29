import CubicIncidenceDefs
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.EvenStage Harborth.Family Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K]

abbrev Row := Fin 11
def Tests (x : Row → K) (D : Row → Row → K) :=
  ∀ e ≤ 8, ∀ h ≤ 8, (∑ p, lagrangeWeight x p *
    (∑ q, lagrangeWeight x q * ((x p + x q) * D p q) * x q ^ h) * x p ^ e) = 0

def tri {R : Type} [CommRing R] (x : Row → R) (a b c : Row) (f : Row → R) :=
  (x b - x c) * f a + (x c - x a) * f b + (x a - x b) * f c

lemma tri_zero {x : Row → K} (hx : Function.Injective x) (a b c : Row) (f : Row → K)
    (h : ∀ k ≤ 8, ∑ p, lagrangeWeight x p * f p * x p ^ k = 0) : tri x a b c f = 0 := by
  obtain ⟨u,v,hv⟩ := Moments.affine hx f 0 1 (by decide) (by decide) h
  unfold tri
  rw [hv,hv,hv]; ring

def six {R : Type} [CommRing R] (x : Row → R) (D : Row → Row → R)
    (a b p i j q : Row) :=
  tri x i j q fun v => tri x a b p fun u => (x u + x v) * D u v

lemma six_zero {x : Row → K} (hx : Function.Injective x) (D : Row → Row → K)
    (z : Tests x D) (a b p i j q : Row) : six x D a b p i j q = 0 := by
  apply tri_zero hx
  intro k hk
  have h := tri_zero hx a b p (fun u => ∑ v, lagrangeWeight x v * ((x u+x v)*D u v) * x v^k)
    (fun e he => z e he k hk)
  refine Eq.trans ?_ h
  simp only [tri,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

end
end Harborth.BasePaper.Spoke.Cubic
