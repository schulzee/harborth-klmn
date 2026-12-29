import TenDescent
import TenDivide
import TenRowLocal
import TenSecondBasic
import TenSecondTrace
import TenSecondKey

/-! K567 §12. Row descent on the enlarged support. Low column powers
make the first slot cyclic once the row powers have been shifted down. -/
namespace Harborth.EvenStage.Ten.Down
open Harborth.Paper1 Harborth.Paper2 Finset Harborth.BasePaper.Spoke
open Harborth.BasePaper.Spoke.Extract (extendTri ext_sym ext_bound ext_value ext_apply)
open Second
noncomputable section
variable {K : Type} [Field K] {D : Data K 9 10} {J B : Arr K} {n : ℕ}
set_option maxHeartbeats 1600000

def Narrow (n : ℕ) (J : Arr K) := ∀ i j k l, J i j k l ≠ 0 →
    i.val ≤ 4 ∧ j.val ≤ 4 ∧ k.val ≤ n ∧ l.val ≤ n

def Small (D : Data K 9 10) (J : Arr K) := ∀ p q k l : ℕ, p ≤ 3 → q ≤ 3 →
  k ≤ 4 → l ≤ 4 → E D J p q k l = 0

lemma traces (sy : ∀ i j k l, J i j k l = J j i l k) (cap : Narrow n J) (s : K) :
    ∃ Q : Tri K 10, Tri.Sym Q ∧ Tri.Width 5 Q ∧ ∀ u v, eval J u s v s = Tri.value Q u v := by
  refine ⟨extendTri 10 (rowTrace J s),ext_sym (rowTrace_sym sy s),?_,
    fun u v => (rowTrace_eval J s u v).symm⟩
  intro i j ne
  unfold extendTri at ne
  split at ne
  next ok =>
    obtain ⟨k,_,nk⟩ := exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨l,_,nl⟩ := exists_ne_zero_of_sum_ne_zero nk
    have z := cap ⟨i.val,ok.1⟩ ⟨j.val,ok.2⟩ k l (fun e => nl (by rw [e,zero_mul,zero_mul]))
    simp only at z
    omega
  contradiction

variable [CharP K 2]
lemma basic_alt (b : Basic D J) (u s : K) : eval J u s u s = 0 := by
  let L : Func K →ₗ[K] K := { toFun W := W u s u s, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  change eval J ∈ LinearMap.ker L
  apply b.pairs
  intro i j k l _
  rw [LinearMap.mem_ker]
  change mono i.val k.val j.val l.val u s u s + mono j.val l.val i.val k.val u s u s = 0
  rw [CharTwo.add_eq_zero]
  unfold mono
  ring

lemma divide_step [Infinite K] (fit : Basic D J) (cap : Narrow (n+1) J)
    (z : ZeroRows D J) :
    ∃ B : Arr K, Divided J B ∧ NextCap B ∧ Narrow n B ∧ (∀ i j k l, B i j k l = B j i l k) := by
  have div (f g : Fin 7) : ∃ A : Extract.Slice K 5, Extract.Step (J f g) A := by
    apply Extract.divide _ D.hx (by decide)
    · intro e h nz
      have := fit.cap f g e h nz
      unfold Cap at this
      omega
    intro i
    apply Extract.both D.hu (show 7 ≤ 10 by decide)
      (A:=fun a b => Extract.at2 (J a b) (D.x i) (D.x i)) _ f g
    intro p q
    rw [← Extract.rows,← eval_extract]
    exact z i _ _
  choose A step using div
  have eq : Divided J (rowPad A) := by
    intro u s v y
    rw [eval_extract,eval_rowPad,Extract.row_step step]
  refine ⟨rowPad A,eq,?_,?_,eq.sym fit.alt.1⟩
  · intro i j k l ne
    unfold rowPad at ne
    split at ne
    next ok =>
      obtain ⟨⟨p,q,hi,ij,nz⟩,⟨s,t,hj,st,nz'⟩⟩ := (step i j).reach
        (i:=⟨k.val,ok.1⟩) (j:=⟨l.val,ok.2⟩) ne
      have c := fit.cap _ _ _ _ nz
      have c' := fit.cap _ _ _ _ nz'
      have ni := cap _ _ _ _ nz
      have nj := cap _ _ _ _ nz'
      unfold Cap at c c'
      simp only at *
      omega
    contradiction
  · intro i j k l ne
    unfold rowPad at ne
    split at ne
    next ok =>
      obtain ⟨⟨p,q,hi,ij,nz⟩,⟨s,t,hj,st,nz'⟩⟩ := (step i j).reach
        (i:=⟨k.val,ok.1⟩) (j:=⟨l.val,ok.2⟩) ne
      have c := fit.cap _ _ _ _ nz
      have c' := fit.cap _ _ _ _ nz'
      have ni := cap _ _ _ _ nz
      have nj := cap _ _ _ _ nz'
      unfold Cap at c c'
      simp only at *
      omega
    contradiction
lemma basic_next [Infinite K] {P : Pairing K 9 10} (ho : orthogonal D.matrix)
    (adj : Adjacency D.matrix) (hp : Path P) (hl : D.lift = lift D.matrix P)
    (ind : D.JointIndependent) (f : Basic D J) (div : Divided J B)
    (sy : ∀ i j k l, B i j k l = B j i l k) (cap : NextCap B) (nar : Narrow n B)
    (test : FirstTests D J) : Basic D B := by
  have cross (p i q j) (np : p ≠ q) (ni : i ≠ j) (bit : D.bit p i q j = true) :
      eval B (D.u i) (D.x p) (D.u j) (D.x q) = 0 := by
    have h := f.cross p i q j np ni bit
    rw [div] at h
    exact (mul_eq_zero.mp h).resolve_left (Extract.add_ne (D.hx.ne np))
  have diag := local_diag (d:=5) D adj ind (by decide) (eval B) (fun a => traces sy nar (D.x a))
    (fun _ _ _ hq hk _ hcase => diagonal_test ho adj hp hl div sy cap test hcase hq hk)
    (fun p q i j np ni => by
      by_cases h : D.bit p i q j = true
      · rw [cross p i q j np ni h,mul_zero]
      · simp [Data.matrix,h])
  refine ⟨fun i j k l h => ?_,⟨sy,?_⟩,cross⟩
  · have := cap _ _ _ _ h
    unfold Cap
    omega
  intro i k
  let G : Tri K 6 := fun e h => B i i e h
  have sg : Tri.Sym G := fun e h => sy i i e h
  have bg : Tri.Bound (extendTri 9 G) := by
    apply ext_bound
    intro e h ne
    have := cap i i e h ne
    omega
  change G k k = 0
  rw [← ext_apply (show 6 ≤ 9 by decide) G k k]
  apply Tri.diagonal_coeff D.hx (ext_sym sg) (Harborth.PoleCoefficients.ordered 9)
  apply Tri.diagonal_polynomial D.hx (by decide) bg
  intro a
  rw [ext_value (by decide)]
  change rowTrace B (D.x a) i i = 0
  rw [← ext_apply (show 7 ≤ 10 by decide) (rowTrace B (D.x a)) i i]
  apply Tri.diagonal_coeff D.hu (ext_sym (rowTrace_sym sy (D.x a))) (D.tournaments adj a)
  intro v
  rw [rowTrace_eval,diag]

#print axioms basic_next
end
end Harborth.EvenStage.Ten.Down
