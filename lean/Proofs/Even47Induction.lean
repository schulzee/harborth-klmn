import Even47Descent
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

def HalfStep (D : B1 a d) (ha : 0 < a) :=
  ∀ i J, Ready D ha (i+1) J →
    ∃ N ∈ spanOf (safe a d), N + rev N = J ∧ H D (wz a d * J * N) = 0

def SquareStep (D : B1 a d) (ha : 0 < a) :=
  ∀ i J, Ready D ha i J → ∀ U, Tower J U → ∀ j, j < level a d →
    Prior D J U (j+1) →
    Compare.square D s u (slices U) (j+1) = HH D (Yslot a d * U (j+1) * U j)

theorem Ready.initial (aa : 2 ≤ a) (dd : 2 ≤ d) (h : Ready D ha i J)
    (half : HalfStep D ha) {U : ℕ → Slot a d} (tower : Tower J U) :
    Initial D J (slices U) := by
  have hB : ∀ p b q, slices U 0 p b q = J b p q p := by
    intro p b q; rw [slices,tower.start]
  cases i with
  | zero =>
    have h0 := h.original
    rw [pow_zero,one_mul] at h0
    exact initial_zero aa dd h0 h.sym h.vanish hB
  | succ i =>
    obtain ⟨N,hn,e,test⟩ := half i J h
    apply initial_response ha h.shape.safe_mem hn e test h.vanish hB
    obtain ⟨V,t,pr,z⟩ := h.history.resolve_left (by omega)
    right
    refine ⟨slices V,pr.1,?_⟩
    intro r b q; rw [slices,t.start]; exact z b r q

theorem finish_stage (aa : 2 ≤ a) (dd : 2 ≤ d)
    (half : HalfStep D ha) (sq : SquareStep D ha) (h : Ready D ha i J) :
    Completed D J := by
  obtain ⟨U,start,cap,div⟩ := cut_exists h.shape.tight
  have tw : Tower J U := ⟨start,fun m => cut_cap (cap m),div⟩
  have pri (j : ℕ) (hj : j ≤ level a d) : Prior D J U (j+1) := by
    induction j with
    | zero => exact ⟨h.initial aa dd half tw,fun m hm ml => by omega⟩
    | succ j ih =>
      have pr := ih (by omega)
      exact response_step tw pr (sq i J h U tw j hj pr)
  have done := pri _ le_rfl
  exact ⟨U,tw,done,end_stage aa dd tw (cap _) h.alt done⟩

theorem alternating_of_steps (aa : 2 ≤ a) (dd : 2 ≤ d)
    (half : HalfStep D ha) (sq : SquareStep D ha) : AlternatingKernel D ha :=
  alternating_of_stages dd (fun _ _ h => finish_stage aa dd half sq h)

#print axioms finish_stage
#print axioms alternating_of_steps
end
end Harborth.Even47.Ordered
