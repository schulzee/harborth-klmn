import Even47KeysTower
import Even47Diagonal
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path
noncomputable section
variable {a d p q m : ℕ} {D : B1 a d} {B : Sequence a d} {U : Slot a d}
set_option maxHeartbeats 1300000

def NoDiag (D : B1 a d) (B : Sequence a d) (m : ℕ) :=
  ∀ p < d, ∀ r : A a,
    Compare.row D u r (fun i q => u i ^ p * u q ^ p * B m r i q) = 0

theorem diag_of_moments
    (h : ∀ p < d, ∀ n < 2*a, Compare.Z D s u B n m p p = 0) :
    NoDiag D B m := by
  intro p hp r
  let F := fun r : A a => Compare.row D u r (fun i q => u i ^ p * u q ^ p * B m r i q)
  have z : (fun t => weight (s (d:=d)) t ^ 2 * F t) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero s_injective
    intro n
    refine Eq.trans ?_ (h p hp n.val n.isLt)
    apply sum_congr rfl
    intro t _
    unfold F; ring
  exact (mul_eq_zero.mp (congrFun z r)).resolve_left (pow_ne_zero 2 (weight_nonzero s_injective r))

theorem initial_diag (h : Initial D U B) : NoDiag D B 0 := by
  apply diag_of_moments
  intro p hp n hn
  let e := n/2
  let l := n-e
  have he : e < a := by unfold e; omega
  have hl : l ≤ a := by unfold l e; omega
  rw [show n=e+l by unfold l e; omega,h _ _ _ _ hp.le hp he.le hl (by unfold l e; omega)]
  have zero : mono (a:=a) (d:=d) ⟨p,e,p,l⟩ + mono ⟨p,e,p,l⟩ = 0 := by
    funext i r q t; simp [CharTwo.add_self_eq_zero]
  rw [zero,mul_zero,map_zero]

theorem positive_diag (h : Positive D U B m) : NoDiag D B m := by
  apply diag_of_moments
  intro p hp n hn
  let e := n/2
  let l := n-e
  have he : e < a := by unfold e; omega
  have hl : l ≤ a := by unfold l e; omega
  rw [show n=e+l by unfold l e; omega,h _ _ _ _ hp.le hp he hl]
  simp [HH,Limits.horizontal,CharTwo.add_self_eq_zero]

abbrev Table (a d : ℕ) := Harborth.EvenStage.Tri (K a d) (2*d)
open Harborth.EvenStage

def rowTable (r : A a) (J : Slot a d) : Table a d := fun p q =>
  ∑ i, ∑ j, recover (u (a:=a)) p.val i * recover (u (a:=a)) q.val j * J i r j r

theorem row_coeff (r : A a) {z : Powers} (hz : colCap d z) (p q : A d) :
    rowTable (d:=d) r (mono z) p q =
      if p.val = z.u ∧ q.val = z.v then s r ^ (z.s+z.y) else 0 := by
  unfold colCap at hz
  have eq : rowTable (d:=d) r (mono z) p q =
      s (d:=d) r ^ (z.s+z.y) *
      ((∑ i, recover (u (a:=a) (d:=d)) p.val i * u i ^ z.u) *
       ∑ j, recover (u (a:=a) (d:=d)) q.val j * u j ^ z.v) := by
    simp only [rowTable,mono,sum_mul]
    simp only [mul_sum,pow_add]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [eq,recover_power u_injective _ (by omega),recover_power u_injective _ (by omega)]
  split_ifs <;> simp_all

theorem row_add (r : A a) (U V : Slot a d) :
    rowTable r (U+V) = rowTable r U + rowTable r V := by
  funext i q; simp [rowTable,mul_add,sum_add_distrib]

theorem row_smul (r : A a) (c : K a d) (U : Slot a d) :
    rowTable r (c • U) = c • rowTable r U := by
  funext i q
  simp only [rowTable,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem table_cap (r : A a) (h : U ∈ spanOf (colCap d)) (i j : A d)
    (hne : rowTable r U i j ≠ 0) : i.val+j.val+3 ≤ 2*d := by
  by_contra hc
  apply hne
  clear hne
  induction h using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨z,hz,rfl⟩ := he
    rw [row_coeff r hz,if_neg (by unfold colCap at hz;omega)]
  | zero => simp [rowTable]
  | add x y _ _ hx hy => simp [row_add,hx,hy]
  | smul c x _ hx => simp [row_smul,hx]

theorem table_eval (r : A a) (h : U ∈ spanOf (colCap d)) (i j : A d) :
    Tri.value (rowTable r U) (u i) (u j) = U i r j r := by
  induction h using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨z,hz,rfl⟩ := he
    have hn := hz
    unfold colCap at hn
    unfold Tri.value
    rw [sum_eq_single_of_mem (⟨z.u,by omega⟩ : A d) (mem_univ _)]
    · rw [sum_eq_single_of_mem (⟨z.v,by omega⟩ : A d) (mem_univ _)]
      · simp [row_coeff r hz,mono,pow_add];ring
      · intro q _ hq
        simp [row_coeff r hz,show q.val ≠ z.v from fun h => hq (Fin.ext h)]
    · intro p _ hp
      simp [row_coeff r hz,show p.val ≠ z.u from fun h => hp (Fin.ext h)]
  | zero => simp [Tri.value,rowTable]
  | add x y _ _ hx hy =>
    rw [row_add,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,← hx,← hy]
    simp [Tri.value,add_mul,sum_add_distrib]
  | smul c x _ hx =>
    rw [row_smul,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,← hx]
    simp [Tri.value,mul_sum,mul_assoc]

def SymRows (U : Slot a d) := ∀ r i j, U i r j r = U j r i r
def AltRows (U : Slot a d) := SymRows U ∧ ∀ r i, U i r i r = 0

theorem table_sym (r : A a) (hs : SymRows U) : Tri.Sym (rowTable r U) := by
  intro p q
  unfold rowTable
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  rw [hs r j i];ring

theorem next_sym {V : Slot a d} (h : AltRows V) (div : V = zSlot a d * U + remainder V) :
    SymRows U := by
  have eq (r i j) : V i r j r = (u i + u j) * U i r j r := by
    have h0 := congrFun (congrFun (congrFun (congrFun div i) r) j) r
    simpa only [Pi.add_apply,Pi.mul_apply,zSlot,remainder,h.2,add_zero] using h0
  intro r i j
  by_cases e : i=j
  · subst j;rfl
  have hn : u (a:=a) i + u j ≠ 0 := by rw [Ne,CharTwo.add_eq_zero,u_injective.eq_iff];exact e
  apply mul_left_cancel₀ hn
  rw [← eq,h.1 r i j,eq,add_comm (u j)]

#print axioms table_eval
#print axioms initial_diag
#print axioms positive_diag
end
end Harborth.Even47.Ordered
