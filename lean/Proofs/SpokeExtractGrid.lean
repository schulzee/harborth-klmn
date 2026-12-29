import SpokeExtractSlice

namespace Harborth.BasePaper.Spoke.Extract
open Finset Harborth.ParallelSmallOdd
noncomputable section
variable {K : Type} [Field K] {a d m n : ℕ}

lemma nested (A : Slice K n) (u v : K) : at2 A u v = series (fun r => series (A r) v) u := by
  simp only [at2, series,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma both {A : Slice K n} {x : Fin m → K} (hx : Function.Injective x) (b : n ≤ m)
    (z : ∀ i j, at2 A (x i) (x j) = 0) : ∀ r t, A r t = 0 := by
  intro r t
  refine series_inj hx b (c:=A r) ?_ t
  intro j
  refine series_inj hx b (c:=fun r => series (A r) (x j)) ?_ r
  intro i
  rw [← nested]; exact z i j

lemma off {A : Slice K n} {x : Fin (m+1) → K} (hx : Function.Injective x) (b : n ≤ m)
    (z : ∀ i j, i ≠ j → at2 A (x i) (x j) = 0) : ∀ r t, A r t = 0 := by
  intro r t
  refine series_inj hx (show n ≤ m+1 by omega) (c:=A r) ?_ t
  intro j
  refine series_inj (hx.comp (show Function.Injective j.succAbove from Fin.succAbove_right_injective)) b
    (c:=fun r => series (A r) (x j)) ?_ r
  intro i
  rw [← nested]; exact z _ j (j.succAbove_ne i)

def swap (A : Box K m n) : Box K n m := fun e h f g => A f g e h

lemma rows (A : Box K m n) (u s v y : K) :
    val A u s v y = at2 (fun f g => at2 (A f g) s y) u v := by
  simp only [val,at2,sum_mul]
  refine sum_congr rfl fun f _ => sum_congr rfl fun g _ =>
    sum_congr rfl fun e _ => sum_congr rfl fun h _ => ?_
  ring

lemma cols (A : Box K m n) (u s v y : K) :
    val A u s v y = at2 (fun e h => at2 (swap A e h) u v) s y := by
  simp only [val,at2,sum_mul,swap]
  have move (T : Fin m → Fin n → Fin n → K) :
      ∑ f, ∑ e, ∑ h, T f e h = ∑ e, ∑ h, ∑ f, T f e h := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  conv_lhs =>
    arg 2
    ext f
    rw [move]
  rw [move]
  refine sum_congr rfl fun e _ => sum_congr rfl fun h _ =>
    sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
  ring

lemma row_step [CharP K 2] {A : Box K m (n+1)} {B : Box K m n}
    (h : ∀ i j, Step (A i j) (B i j)) (u s v y : K) :
    val A u s v y = (s+y) * val B u s v y := by
  rw [rows,rows,at2,at2]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [(h i j).eval]
  ring

lemma col_step [CharP K 2] {A : Box K (m+1) n} {B : Box K n m}
    (h : ∀ i j, Step (swap A i j) (B i j)) (u s v y : K) :
    val A u s v y = (u+v) * val (swap B) u s v y := by
  rw [cols,cols,at2,at2]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [(h i j).eval]
  unfold swap
  ring

def flipBox (A : Box K m n) : Box K m n := fun f g e h => A g f h e

lemma flip_eval (A : Box K m n) (u s v y : K) :
    val (flipBox A) u s v y = val A v y u s := by
  unfold val flipBox
  rw [sum_comm]
  refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => sum_congr rfl fun h _ => ?_
  ring

lemma val_off [Infinite K] {A : Box K m n}
    (z : ∀ u s v y, u ≠ v → s ≠ y → val A u s v y = 0) : A = 0 := by
  have emb (k : ℕ) : Function.Injective (fun i : Fin (k+1) => Infinite.natEmbedding K i.val) :=
    (Infinite.natEmbedding K).injective.comp Fin.val_injective
  funext f g e h
  refine off (emb n) le_rfl (A:=A f g) ?_ e h
  intro p q pq
  let x := fun i : Fin (n+1) => Infinite.natEmbedding K i.val
  refine off (emb m) le_rfl (A:=fun f g => at2 (A f g) (x p) (x q)) ?_ f g
  intro i j ij
  rw [← rows]
  exact z _ _ _ _ ((emb m).ne ij) ((emb n).ne pq)

end
end Harborth.BasePaper.Spoke.Extract
