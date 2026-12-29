import ParallelSmallOddLocal
import ParallelSmallOddLift

/-! The spoke, grid and mixed bilinear tests on the actual ribbon matrix. -/
namespace Harborth.ParallelSmallOdd
open Harborth.Paper1 Harborth.BasePaper.Pencil Harborth.Upper Finset
noncomputable section
variable {K I J : Type} [Field K] [Fintype I] [Fintype J] {l m n d b : ℕ}

def vec (b : ℕ) (x y : ℕ → K) : Box K b →ₗ[K] K where
  toFun f := ∑ r, ∑ s, f r s * x r.val * y s.val
  map_add' := by intros; simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' := by intros; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum,mul_assoc]

lemma vec_apply (x y : ℕ → K) (f : Box K b) :
    vec _ x y f = ∑ r, ∑ s, f r s * x r.val * y s.val := rfl

lemma vec_mono (x y : ℕ → K) (r s : Fin (b+1)) :
    vec _ x y (monoBiv r s) = x r.val * y s.val := by
  simp [vec_apply,monoBiv,ite_and]

structure Port (K I : Type) (l m n : ℕ) where
  edge : I → Edge l m n
  wt : I → ℕ → K
  val : I → ℕ → K

variable (L : Port K I l m n) (R : Port K J l m n)
    (P : TripArc.Stars l m n)

def pair (b : ℕ) : Box K (b+1) →ₗ[K] Box K b where
  toFun f a c := ∑ i, ∑ j, L.wt i a.val * R.wt j c.val *
    vec _ (L.val i) (R.val j) f * P.matrix K (L.edge i) (R.edge j)
  map_add' := by intros; funext a c; simp only [map_add,mul_add,add_mul,sum_add_distrib,Pi.add_apply]
  map_smul' := by
    intros; funext a c
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,mul_sum,RingHom.id_apply]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma pair_apply (f : Box K (b+1)) (a c : Fin (b+1)) :
    pair L R P b f a c = ∑ i, ∑ j, L.wt i a.val * R.wt j c.val *
      vec _ (L.val i) (R.val j) f * P.matrix K (L.edge i) (R.edge j) := rfl

lemma pair_zero (f : Box K (b+1))
    (z : ∀ i j, P.matrix K (L.edge i) (R.edge j) ≠ 0 → vec _ (L.val i) (R.val j) f = 0) :
    pair L R P b f = 0 := by
  funext a c
  rw [pair_apply]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases e : P.matrix K (L.edge i) (R.edge j) = 0
  · rw [e,mul_zero]
  · rw [z i j e,mul_zero,zero_mul]

namespace Grid
variable (G : Grid K l m)
def S (i : Fin n) : Port K (Term l m) l m n :=
  ⟨starC i,fun u a => (den G.w u)⁻¹ * G.w u ^ a,fun u r => G.w u ^ r⟩
def U (d : ℕ) : Port K (Fin l × Fin m) l m n :=
  ⟨Sum.inl,fun p a => G.base p.1 p.2 * lift (d-1) a (G.t p.2) (G.s p.1),
    fun p r => lift d r (G.t p.2) (G.s p.1)⟩

lemma split_chain (d a r : ℕ) (i : Fin n) (f : Edge l m n → K) :
    ∑ e, G.chain d a r i e * f e =
      (∑ p, (G.S i).wt p a * (G.S i).val p r * f ((G.S i).edge p)) +
      ∑ p, (G.U (n:=n) d).wt p a * (G.U (n:=n) d).val p r * f ((G.U (n:=n) d).edge p) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,chain,S,U,starC,Sum.elim_inl,
    Sum.elim_inr,ite_mul,zero_mul,grid,spoke]
  conv_lhs => rhs; rhs; rw [sum_comm]
  simp only [sum_ite_eq',mem_univ,if_true]
  abel

lemma pair_mono (r s : Fin (b+2)) (a c : Fin (b+1)) :
    pair L R P b (monoBiv r s) a c =
    ∑ i, (L.wt i a.val * L.val i r.val) *
      ∑ j, (R.wt j c.val * R.val j s.val) * P.matrix K (L.edge i) (R.edge j) := by
  rw [pair_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [vec_mono]; ring

variable [CharP K 2]
theorem balance_mono (hd : 0 < d) (hm : m = 2*d) (hl : l + 2*d = 2*b+3)
    (i j : Fin n) (r s : Fin (b+2)) (a c : Fin (b+1)) :
    pair (G.S i) (G.S j) P b (monoBiv r s) a c +
    pair (G.S i) (G.U d) P b (monoBiv r s) a c +
    (pair (G.U d) (G.S j) P b (monoBiv r s) a c +
    pair (G.U d) (G.U d) P b (monoBiv r s) a c) = 0 := by
  have h := P.matrix_product (G.cycle hd hm hl a r i) (G.cycle hd hm hl c s j)
  simp_rw [mul_assoc,← mul_sum] at h
  rw [G.split_chain] at h
  simp_rw [G.split_chain,mul_add,sum_add_distrib] at h
  simpa only [pair_mono] using h

omit [CharP K 2] in
lemma mono_expand (f : Box K b) :
    f = ∑ r, ∑ s, f r s • monoBiv r s := by
  funext i j
  simp [Finset.sum_apply,monoBiv,ite_and]

theorem balance (hd : 0 < d) (hm : m = 2*d) (hl : l + 2*d = 2*b+3)
    (i j : Fin n) (f : Box K (b+1)) :
    pair (G.S i) (G.S j) P b f + pair (G.S i) (G.U d) P b f +
    (pair (G.U d) (G.S j) P b f + pair (G.U d) (G.U d) P b f) = 0 := by
  rw [mono_expand f]
  simp only [map_sum,map_smul,← sum_add_distrib,← smul_add]
  refine sum_eq_zero fun r _ => sum_eq_zero fun s _ => ?_
  rw [show pair (G.S i) (G.S j) P b (monoBiv r s) + pair (G.S i) (G.U d) P b (monoBiv r s) +
    (pair (G.U d) (G.S j) P b (monoBiv r s) + pair (G.U d) (G.U d) P b (monoBiv r s)) = 0
    by funext a c; exact G.balance_mono P hd hm hl i j r s a c,smul_zero]

#print axioms balance
end Grid
end
end Harborth.ParallelSmallOdd
