import Even47KeysTriangle
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path
noncomputable section
variable {a d m : ℕ} {D : B1 a d} {B : Sequence a d} {U V : Slot a d}
set_option maxHeartbeats 950000

def rowFunctional (D : B1 a d) (B : Sequence a d) (m : ℕ) :
    Slot a d →ₗ[K a d] K a d where
  toFun J := ∑ r, weight s r ^ 2 * s r *
    Compare.row D u r (fun i j => B m r i j * J i r j r)
  map_add' := by intros; simp [Compare.row,mul_add,sum_add_distrib]
  map_smul' := by
    intros
    simp only [Compare.row,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem rowFunctional_mono (D : B1 a d) (B : Sequence a d) (m : ℕ) (e : Powers) :
    rowFunctional D B m (mono e) = Compare.Z D s u B (e.s+e.y+1) m e.u e.v := by
  change (∑ r, weight s r ^ 2 * s r *
    Compare.row D u r (fun i j => B m r i j * mono e i r j r)) = _
  simp only [Compare.Z,Compare.row,mono,pow_add,mul_sum,pow_one]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem expand_square (D : B1 a d) (B : Sequence a d) (m : ℕ)
    (S : Finset Powers) (f : Powers → K a d) (hs : ∀ z ∈ S, colCap d z)
    (h : AltRows U) (rep : U = ∑ z ∈ S, f z • mono z)
    (hprev : ∀ r i j, B m r i j = (u i + u j) * U i r j r)
    (hnext : ∀ r i j, B (m+1) r i j = U i r j r) :
    Compare.square D s u B (m+1) =
      ∑ e ∈ S with e.v < e.u, f e * Compare.Z D s u B (e.s+e.y+1) m e.u e.v := by
  trans rowFunctional D B m (lower a d S f)
  · change _ = ∑ r, weight s r ^ 2 * s r *
      Compare.row D u r (fun i j => B m r i j * lower a d S f i r j r)
    simp only [Compare.square,hnext,hprev]
    apply sum_congr rfl; intro r _
    rw [← row_half D r (lower_cap S f hs) (lower_half S f hs h rep r)]
  · rw [lower,map_sum]
    exact sum_congr rfl fun e _ => by rw [map_smul,smul_eq_mul,rowFunctional_mono]

#print axioms expand_square
end
end Harborth.Even47.Ordered
