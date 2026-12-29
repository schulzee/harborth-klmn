import Even47KeysExpand
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path
noncomputable section
variable {a d j : ℕ} {D : B1 a d} {J : Slot a d} {U : ℕ → Slot a d}
set_option maxHeartbeats 900000

def slices (U : ℕ → Slot a d) : Sequence a d := fun m r i q => U m i r q r

theorem tower_quotient (tower : Tower J U) (alt : AltRows (U j)) (r : A a) (i q : A d) :
    slices U j r i q = (u i + u q) * U (j+1) i r q r := by
  have e := congrFun (congrFun (congrFun (congrFun (tower.div j) i) r) q) r
  simpa only [slices,Pi.add_apply,Pi.mul_apply,zSlot,remainder,alt.2,add_zero] using e

def Prior (D : B1 a d) (J : Slot a d) (U : ℕ → Slot a d) (j : ℕ) :=
  Initial D J (slices U) ∧ ∀ m, 0 < m → m < j → Positive D (U m) (slices U) m

theorem divisions (hd : 0 < d) (tower : Tower J U) (alt : AltRows J)
    (prior : Prior D J U j) : ∀ m ≤ j, AltRows (U m) := by
  intro m hm
  induction m with
  | zero => rwa [tower.start]
  | succ m ih =>
    have h : NoDiag D (slices U) m := by
      by_cases e : m = 0
      · subst m; exact initial_diag prior.1
      exact positive_diag (prior.2 m (by omega) hm)
    exact next_alt hd (tower.cap m) (tower.cap (m+1)) (ih (by omega)) (tower.div m)
      (D:=D) h

theorem quotients_of_prior (hd : 0 < d) (tower : Tower J U) (alt : AltRows J)
    (prior : Prior D J U j) : Compare.quotients u (slices U) (j+1) := by
  intro m hm r i q _
  exact (tower_quotient tower (divisions hd tower alt prior m (by omega)) r i q).symm

theorem expansion_of_prior (hd : 0 < d) (tower : Tower J U) (alt : AltRows J)
    (prior : Prior D J U (j+1))
    (S : Finset Powers) (f : Powers → K a d) (hs : ∀ z ∈ S, colCap d z)
    (rep : U (j+1) = ∑ z ∈ S, f z • mono z) :
    Compare.square D s u (slices U) (j+1) =
      ∑ e ∈ S with e.v < e.u, f e *
        Compare.Z D s u (slices U) (e.s+e.y+1) j e.u e.v := by
  have h := divisions hd tower alt prior
  exact expand_square D _ j S f hs (h _ le_rfl) rep
    (tower_quotient tower (h j (by omega))) (fun _ _ _ => rfl)

theorem response_step (tower : Tower J U) (prior : Prior D J U (j+1))
    (sq : Compare.square D s u (slices U) (j+1) = HH D (Yslot a d * U (j+1) * U j)) :
    Prior D J U (j+2) := by
  refine ⟨prior.1,fun m hm hlt => ?_⟩
  by_cases e : m = j+1
  · subst m
    exact positive_response (tower.cap _) (tower.div _) sq
  · exact prior.2 m hm (by omega)

#print axioms divisions
#print axioms quotients_of_prior
#print axioms expansion_of_prior
#print axioms response_step
end
end Harborth.Even47.Ordered
