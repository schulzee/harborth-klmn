import SplitAllBasis

/-! Card 142 Theorem 1. Different cells can use different lists of labels. -/
namespace Harborth.SplitAll.Select
open Finset Matrix Harborth.EvenStage.BundleAll
noncomputable section
variable {K U V E : Type} [Field K] [Fintype U] [Fintype V] [Fintype E] {N q : ℕ}
set_option maxHeartbeats 2000000

def ev (Q : Fin q → U → K) (x : K) : U → K := fun u => series (fun i => Q i u) x

omit [Fintype V] in
lemma apply_ev (A : Matrix V U K) (Q : Fin q → U → K) (x : K) :
    A *ᵥ ev Q x = ev (fun j => A *ᵥ Q j) x := by
  funext i
  simp only [ev,series,mulVec,dotProduct,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype U] in
lemma ev_roots (x : Fin N → K) (hx : Function.Injective x) (Q : Fin q → U → K)
    (S : U → Finset (Fin N)) (many : ∀ u, q ≤ (S u).card)
    (zeros : ∀ u i, i ∈ S u → ev Q (x i) u = 0) : Q = 0 := by
  funext j u
  exact interpolate hx (fun k => Q k u) (A:=q-1) (by intros;omega)
    (S u) (by have := many u; have := j.isLt; omega) (zeros u) j

def flipped (B : Matrix V E K) (F : Matrix E U K) (H : E → Finset (Fin N))
    (i : Fin N) (z : U → K) : V → K :=
  B *ᵥ fun e => if i ∈ H e then (F *ᵥ z) e else 0

theorem injective_edits (x : Fin N → K) (hx : Function.Injective x)
    (Z : Finset (Fin N)) (large : q ≤ Z.card)
    (B : Matrix V E K) (F : Matrix E U K)
    (binj : Function.Injective B.mulVec) (finj : Function.Injective F.mulVec)
    (H : E → Finset (Fin N)) (sub : ∀ e, H e ⊆ Z)
    (hit : ∀ e, q ≤ (Zᶜ ∪ H e).card) (miss : ∀ e, q ≤ (Z \ H e).card)
    (Q : Fin q → U → K) (P : Fin q → V → K)
    (common : ∀ i ∈ Z, ev P (x i) = flipped B F H i (ev Q (x i)))
    (other : ∀ i ∉ Z, ev P (x i) = 0 → ev Q (x i) = 0) :
    Q = 0 ∧ P = 0 := by
  classical
  obtain ⟨R,eq⟩ := left B binj
  let f := fun i e => if i ∈ H e then (F *ᵥ ev Q (x i)) e else 0
  have lift (i) (hi : i ∈ Z) :
      ev (fun j => R *ᵥ P j) (x i) = f i := by
    rw [← apply_ev,common i hi,flipped,mulVec_mulVec,eq,one_mulVec]
  have rz : (fun j => R *ᵥ P j) = 0 := by
    apply ev_roots x hx _ _ miss
    intro e i hi
    obtain ⟨h,k⟩ := mem_sdiff.mp hi
    rw [lift i h]; simp [f,k]
  have zero (i) (hi : i ∈ Z) : f i = 0 := by
    rw [← lift i hi,rz]
    funext e; simp [ev,series]
  have pz : P = 0 := by
    apply ev_roots x hx P (fun _ => Z) (fun _ => large)
    intro v i hi
    rw [common i hi]
    change (B *ᵥ f i) v = 0
    rw [zero i hi,mulVec_zero];rfl
  have fz : (fun j => F *ᵥ Q j) = 0 := by
    apply ev_roots x hx _ _ hit
    intro e i hi
    rw [← apply_ev]
    rcases mem_union.mp hi with no|yes
    · rw [other i (mem_compl.mp no) (by rw [pz];funext v;simp [ev,series]),mulVec_zero]
      rfl
    simpa [f,yes] using congrFun (zero i (sub e yes)) e
  refine ⟨?_,pz⟩
  funext i
  apply finj
  change F *ᵥ Q i = F *ᵥ 0
  rw [mulVec_zero]
  exact congrFun fz i
#print axioms injective_edits
end
end Harborth.SplitAll.Select
