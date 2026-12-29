import SplitAllBoundary
import SplitAll
/-! Corollary 1a. The narrow strip on two sufficiently large classes. -/
namespace Harborth.SplitAll
open Harborth.EvenScalar Harborth.EvenScalar.Grid Harborth.EvenStage.OddTwo.Star
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {n N a b p : ℕ}
variable {x : Fin n → K} {y : Fin N → K} {Q : K → K → K → K}
set_option maxHeartbeats 1600000

def mask (K : Type) [Field K] (T : Tournament (Fin n)) (i j : Fin n) : K :=
  tourEntry (T.adj i j)

theorem tournament_strip (φ : GenField n (ZMod 2) →+* K) (gen : x = φ ∘ genNodes n (ZMod 2))
    (hx : Function.Injective x) (hy : Function.Injective y)
    (size : a+b+3 = n) (small : min (a+1) (b+1) ≤ 2) (box : Box a p b Q)
    (rep : ∀ u, Rep a b (fun s w => Q s u w))
    (S : Finset (Fin N)) (lo : p < S.card) (hi : S.card+p+1 ≤ N)
    (T : Tournament (Fin n)) {M : Fin N → Fin n → Fin n → K}
    (pat : ∀ z, ∃ σ θ : Fin n → K, ∀ i j, i ≠ j →
      M z i j = (if z ∈ S then mask K T i j else 0) + σ i + θ j)
    (h : Tests x y a b p M Q) : Q = 0 := by
  apply clear_strip hy box.middle _ lo
  intro z hz
  obtain ⟨f,ef⟩ := rep (y z)
  have zero : f = 0 := by
    apply small_width size small φ T
    intro r hr l hl
    rw [← gen,← ef]
    have eq : response T x (fun s w => Q s (y z) w) r l =
        localTest x (mask K T) (fun s w => Q s (y z) w) r l := by
      simp only [response,localTest,tested,mask,lagWt_eq_lagrangeWeight,CharTwo.sub_eq_add]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [eq]
    refine isolate hy le_rfl (fun z =>
      localTest x (mask K T) (fun s w => Q s (y z) w) r l) ?_ z hz
    intro t ht
    rw [← h r l t hr hl (by omega),← sum_filter_of_ne (s:=univ) (p:=fun i => i ∈ S)
      (f:=fun z => lagrangeWeight y z * y z ^ t * localTest x (M z) (fun s w => Q s (y z) w) r l) ?_]
    · simp only [filter_mem_eq_inter,univ_inter]
      apply sum_congr rfl
      intro u hu
      obtain ⟨σ,θ,g⟩ := pat u
      rw [clean_test hx (by omega) _ (box.first (y u)) (fun s => box.last s (y u))
        (by omega : r+a+3 ≤ n) (by omega : l+b+3 ≤ n) _
        (fun i j => if u ∈ S then mask K T i j else 0) σ θ g]
      simp [hu]
    intro u _ bad
    by_contra hu
    obtain ⟨σ,θ,g⟩ := pat u
    rw [clean_test hx (by omega) _ (box.first (y u)) (fun s => box.last s (y u))
      (by omega : r+a+3 ≤ n) (by omega : l+b+3 ≤ n) _
      (fun i j => if u ∈ S then mask K T i j else 0) σ θ g] at bad
    simp [hu,localTest] at bad
  intro s w
  have e := congrFun (congrFun ef s) w
  simpa [zero,evalBiv] using e
#print axioms tournament_strip
end
end Harborth.SplitAll
