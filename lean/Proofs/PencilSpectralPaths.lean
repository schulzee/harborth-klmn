import PencilSpectralJump

/-! A dual path certificate. A list starts with the last edge traversed on the path
from the exterior. Its pairing with a cycle is the integral of that cycle.
The certificate uses only the crossing support, the local orders and edge chains,
without reference to the projective labels, tensor or operator. -/
namespace Harborth.BasePaper.Pencil.Spectrum
open Harborth.Upper Harborth.Ribbon
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a b c : ℕ}
  (D : Drawing a b c)
abbrev Path (a b c : ℕ) := List (E a b c)
abbrev Cut (a b c : ℕ) := Vertex a b c → Path a b c

def Fit (K : Type) [Field K] (cut : Cut a b c) (d : E a b c) (p : Path a b c) : Prop :=
  ∀ v, incident v d → ∀ f : E a b c → K, cycle PL.first PL.lastV f →
    f d = 0 → (∀ e, Meet D e d → f e = 0) →
    (p.map f).sum = ((cut v).map f).sum + ∑ e, if ordered D v e d then f e else 0

inductive Clear (K : Type) [Field K] (cut : Cut a b c) : Path a b c → Prop
  | nil : Clear K cut []
  | cons {d p} : Fit D K cut d p → Clear K cut p → Clear K cut (d::p)

structure Paths (K : Type) [Field K] where
  cut : Cut a b c
  side : E a b c → Path a b c
  ok : ∀ d, Clear D K cut (side d)
  fit : ∀ d, Fit D K cut d (side d)

variable (L : Labels K a b c) (z : Z K a b c)

def integrate (p : Path a b c) : End K a b c := (p.map (J L z)).sum

omit [CharP K 2] in
lemma integrate_apply (p : Path a b c) (d : E a b c) (i) :
    integrate L z p (X L d) i = (p.map (fun e => J L z e (X L d) i)).sum := by
  unfold integrate
  induction p <;> simp_all

lemma aligned {p : Path a b c} {d : E a b c} {cut : Cut a b c}
    (hx : ∀ e d, Meet D e d → atPair L a b c (symmMap K _ z) e d = 0)
    (hp : Fit D K cut d p) (v) (hd : incident v d) (i) :
    integrate L z p (X L d) i = integrate L z (cut v) (X L d) i + prefixAt L D z v d i := by
  rw [integrate_apply,integrate_apply]
  exact hp v hd _ (J_cycle L z d i) (by rw [J_self]; rfl)
    (fun _ h => by rw [J_other L D z hx h]; rfl)

def assigned (P : Paths D K) (d : E a b c) : Space K a b c :=
  α L z d • X L d + integrate L z (P.side d) (X L d)

lemma assigned_test (P : Paths D K) (hz : LocalTests L D z)
    (hx : ∀ e d, Meet D e d → atPair L a b c (symmMap K _ z) e d = 0) (i) :
    Test L (fun d => assigned D L z P d i) := by
  rw [at_vertex]
  intro v j
  have hv := (at_vertex L).mp (test_linear L (integrate L z (P.cut v)) i) v j
  refine Eq.trans ?_ ((congrArg₂ (· + ·) (glue L D z v hz i j) hv).trans (zero_add _))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : incident v d
  · simp only [assigned,Pi.add_apply,Pi.smul_apply,smul_eq_mul,aligned D L z hx (P.fit d) v hd]
    ring
  · simp [W,hd]

variable [Infinite K]

theorem global (P : Paths D K) (hz : LocalTests L D z)
    (hx : ∀ e d, Meet D e d → atPair L a b c (symmMap K _ z) e d = 0) :
    ∃ M : End K a b c, ∀ d p, Fit D K P.cut d p →
      (M + integrate L z p) (X L d) = α L z d • X L d := by
  obtain ⟨M,hM⟩ := operator (Y:=assigned D L z P) (assigned_test D L z P hz hx)
  refine ⟨M,fun d p h => ?_⟩
  funext i
  have hd : incident (ends d).1 d := .inl rfl
  simp only [LinearMap.add_apply,hM,assigned,Pi.add_apply,aligned D L z hx (P.fit d) _ hd,
    aligned D L z hx h _ hd]
  rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]

#print axioms global
end
end Harborth.BasePaper.Pencil.Spectrum
