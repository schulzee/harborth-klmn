import SplitAllHalf
import BundleAllVertical

/-! Card 129, §5.2. Exhaustion of the row degree after the column finish. -/
namespace Harborth.EvenStage.BundleAll
open Harborth.PoleCoefficients OrderOne.Shift Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] [CharP K 2] [Infinite K] {a d m n L i : ℕ}
    {J : Array4 K m n}
set_option maxHeartbeats 1600000
namespace Vertical

omit [Infinite K] in
lemma alt_eval (b : Alt4 J) (u s : K) : value J u s u s = 0 := by
  let F : Func K →ₗ[K] K := { toFun W := W u s u s, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  change value J ∈ LinearMap.ker F
  apply pairs_of_alt b
  intro i j k l _
  rw [LinearMap.mem_ker]
  change mono i.val k.val j.val l.val u s u s + mono j.val l.val i.val k.val u s u s = 0
  rw [CharTwo.add_eq_zero]
  unfold mono
  ring

variable (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (t : Fin (2*d))
    (hd : 3 ≤ d) (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (ind : D.JointIndependent)
include hd ho adj ind

theorem exhaust (z : ℕ) (stop : 2*a < i+z) (cp : Cap a d i J)
    (alt : Alt4 J) (cr : ZeroCross D (value J))
    (key : OneHalf (D.along (root r t)) J) (sm : Small (D.along (root r t)) J) : J = 0 := by
  induction z generalizing J i with
  | zero =>
    funext f g e h
    by_contra nz
    have := cp _ _ _ _ nz
    omega
  | succ z ih =>
    let G := D.along (root r t)
    have tr := trace_row D r t ho adj ind cp alt cr key
    have van : Common D J := by
      apply local_zero G adj ind hd (value J) (fun p => row_poly cp alt.1 (D.x p)) (alt_eval alt) tr
      intro p q k l hp hq hk hl
      exact sm p q k l hp (by omega) hk (by omega)
    obtain ⟨B,dv,cb,sy⟩ := divide D cp alt.1 van
    have crossB : ZeroCross D (value B) := by
      intro j u k v ne uv bit
      have eq := cr j u k v ne uv bit
      rw [dv,← CharTwo.sub_eq_add] at eq
      exact (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr (D.hx.ne ne))
    have sq := close G adj tr van
    have altB : Alt4 B := ⟨sy,diagonal D r t hd ho adj ind cb sy crossB dv sq⟩
    have zero := ih (i:=i+1) (by omega) cb altB crossB (next_half G cb dv sm sq)
      (inherit_small D r t cb dv sm)
    apply value_zero
    funext u s v y
    rw [dv,zero]
    simp [value,OrderOne.Shift.val]

theorem terminal (alt : Alt4 J) (cap : EndCols a d L J)
    (cond : Conditions D r t L (value J)) (small : Small (D.along (root r t)) J) : J = 0 := by
  obtain ⟨cp,one⟩ := start D r t alt cap cond
  exact exhaust D r t hd ho adj ind (2*a+1) (by omega) cp alt cond.1 one small
end Vertical

theorem column_terminal (D : Odd a d) (hx : D.x = EvenStage.rows _ _) (hu : D.u = EvenStage.cols _ _)
    (ha : 3 ≤ a) (hd : 3 ≤ d) (la : L < a) (ld : L < d)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) : ColumnTerminal D L := by
  let := OddTwo.infinite_field a d
  let := charP_genField_zmod2 (2*a+1+2*d)
  intro r t m n A alt cap cond
  have ind : D.JointIndependent := by
    intro v w
    obtain ⟨δ,e⟩ := generic_velocity (n:=2*a+1+2*d) (Fin.addCases v w)
    refine ⟨δ,fun j => ?_,fun j => ?_⟩
    · simp [hx,EvenStage.rows,e]
    · simp [hu,EvenStage.cols,e]
  exact Vertical.terminal D r t hd ho adj ind alt cap cond
    (vertical_tests D hx hu ha hd la ld r t A alt cap cond)

#print axioms column_terminal
end
end Harborth.EvenStage.BundleAll
