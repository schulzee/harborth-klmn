import PoleCoefficientsSuccessor
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d i L : ℕ}
    (D : Data K (2*a+1) (2*d))
    (T : Fin (2*d) → Tournament (Fin (2*a+1))) {W U : Func K}
    {A : Pairing K (2*a+1) (2*d)}

lemma successor (hd : 1 ≤ d) (ind : Tri.Independent D.x)
    (ord : Ordered D T) (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) (hp : Path A)
    (hl : D.lift = lift D.matrix A) (w : W ∈ Loose a d L (i+1)) (sy : EvenStage.flip W = W)
    (cross : ZeroCross D U) (div : U = fun u s v y => (u-v)*W u s v y) (test : Tests D U a)
    (edge : ∀ p ≤ d, ∀ q < d, raw D p q (a-1) (a-1) U = 0) :
    W ∈ Alternating a d L (i+1) := by
  have z : ZeroCross D W := by
    intro p j q k h g b
    have hz := cross p j q k h g b
    rw [div] at hz
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (D.hu.ne g))
  apply reassemble D hd w sy
  intro j s
  rw [← tri_eval D w]
  apply odd_alternating D.hx ind (tri_sym D w sy _) (tri_bound D w _) (T j) _ s
  intro k hk
  let R := fun j => response (T j) D.x (fun s y => W (D.u j) s (D.u j) y) k k
  have E : (fun j => lagWt D.u j ^ 2 * R j) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero D.hu
    intro t
    have H := path_zero D ho adj hp hl (symmetric_room D w sy) sy div test edge
      (p:=t.val-t.val/2) (q:=t.val/2) (by omega) (by omega) hk
    rw [test_common D T ord z,show t.val-t.val/2+t.val/2=t.val by omega] at H
    exact H
  have nz : lagWt D.u j ≠ 0 := by rw [lagWt_eq_lagrangeWeight]; exact lagrangeWeight_ne_zero D.hu j
  have hr : R j = 0 := (mul_eq_zero.mp (congrFun E j)).resolve_left (pow_ne_zero _ nz)
  simpa only [response,tri_eval D w] using (show response (T j) D.x
    (fun s y => W (D.u j) s (D.u j) y) k k = 0 from hr)

theorem descent (ha : 1 ≤ a) (hd : 1 ≤ d) (φ : GenField (2*a+1) (ZMod 2) →+* K)
    (hx : D.x = φ ∘ genNodes (2*a+1) (ZMod 2)) (axes : Axes D)
    (ind : Tri.Independent D.x) (ord : Ordered D T) (ho : orthogonal D.matrix)
    (adj : Adjacency D.matrix) (hp : Path A) (hl : D.lift = lift D.matrix A)
    (bin : ∀ p j q k, D.lift p j q k ^ 2 = D.lift p j q k)
    (alt : W ∈ Alternating a d L i) (cross : ZeroCross D W)
    (key : ∃ N ∈ Room a d i, Half W N ∧ D.quad D.lift (halfKey W N) = 0)
    (test : Tests D W a) : W = 0 := by
  generalize eq : 2*d-i = n
  induction n generalizing i W with
  | zero =>
    have le : Alternating (K:=K) a d L i ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨f,e,g,t,h,_⟩
      unfold Allowed Fits at h; omega
    exact le alt
  | succ n ih =>
    obtain ⟨Q,hq⟩ := row_quotient D ha alt
    obtain ⟨zero,edge,next⟩ := stage D T Q W hd ha φ hx axes ord hq alt cross ho adj hp hl bin key test
    obtain ⟨V,w,div,sy⟩ := divide D hd alt zero
    have hV := successor D T hd ind ord ho adj hp hl w sy cross div test edge
    obtain ⟨tests,z,half⟩ := next V hV div
    have v := ih hV z half tests (by omega)
    rw [div,v]; funext u s v y; simp

theorem translated_zero (ha : 1 ≤ a) (hd : 1 ≤ d) (φ : GenField (2*a+1) (ZMod 2) →+* K)
    (hx : D.x = φ ∘ genNodes (2*a+1) (ZMod 2)) (axes : Axes D)
    (ind : Tri.Independent D.x) (ord : Ordered D T) (ho : orthogonal D.matrix)
    (adj : Adjacency D.matrix) (hp : Path A) (hl : D.lift = lift D.matrix A)
    (bin : ∀ p j q k, D.lift p j q k ^ 2 = D.lift p j q k)
    (alt : W ∈ Alternating a d L 0) (cross : ZeroCross D W)
    (key : Tiers D L W) (test : Tests D W a) : W = 0 :=
  descent D T ha hd φ hx axes ind ord ho adj hp hl bin alt cross (initial_half D alt key) test

#print axioms translated_zero
end
end Harborth.PoleCoefficients
