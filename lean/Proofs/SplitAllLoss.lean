import SplitAllLossMoment
namespace Harborth.SplitAll.Loss
open Harborth.Paper1 Harborth.EvenStage Harborth.BasePaper.Spoke Harborth.BasePaper.Spoke.Convex Finset
noncomputable section
variable {K : Type} [Field K] {a d c n : ℕ}
set_option maxHeartbeats 2600000

abbrev Index (a d : ℕ) := Fin (2*a+1) × Fin (2*d) × Fin (2*a+1) × Fin (2*d)
def rev (e : Index a d) : Index a d := (e.2.2.1,e.2.2.2,e.1,e.2.1)

variable (u : Fin (2*a+1) → K) (t : Fin (2*d) → K) (w : Rim (2*a+1) (2*d) → ℕ)
    (J : Extract.Box K c n)

def weight (e : Index a d) :=
  let i := e.1
  let j := e.2.2.1
  let x := e.2.1
  let y := e.2.2.2
  disk K w i x j y * lagrangeWeight u i * lagrangeWeight t x *
    lagrangeWeight u j * lagrangeWeight t y * (u i + u j) * (t x + t y) *
    Extract.val J (t x) (u i) (t y) (u j)

variable [CharP K 2]
lemma vanish (hu : Function.Injective u) (ht : Function.Injective t) (hw : Function.Injective w)
    (cap : Caps a d J) (p q r s : ℕ) (hp : p+q ≤ 2*a)
    (hr : r+s+2 ≤ 2*d) (hm : p+q+r+s+1 ≤ a+d) :
    wtSum (weight u t w J) (fun e => u e.1) (fun e => u e.2.2.1)
      (fun e => t e.2.1) (fun e => t e.2.2.2) ∅ ∅ p q r s = 0 := by
  have e := contract_wide u t (disk K w) J hu ht (disk_adj w hw) (disk_kill w) cap
    (p+1) q r s (by omega) hr (by omega) (by omega)
  have f := contract_wide u t (disk K w) J hu ht (disk_adj w hw) (disk_kill w) cap
    p (q+1) r s (by omega) hr (by omega) (by omega)
  refine Eq.trans ?_ ((congrArg₂ (· + ·) e f).trans (add_zero _))
  simp only [wtSum,weight,Index,Fintype.sum_prod_type,contract,LinearMap.coe_mk,
    AddHom.coe_mk,tab,mon,prod_empty,mul_one,← sum_add_distrib,pow_succ]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def Cross (e : Index a d) :=
  e.1 ≠ e.2.2.1 ∧ e.2.1 ≠ e.2.2.2 ∧ alt w e.1 e.2.2.1 e.2.1 e.2.2.2

def Covered (lost : Index a d → Prop) := ∀ e, Cross w e → lost e →
  ∃ A B : Finset K, A.card ≤ 2*a ∧ B.card+2 ≤ 2*d ∧ A.card+B.card+2 ≤ a+d ∧
    u e.1 + u e.2.2.1 ∉ A ∧ t e.2.1 + t e.2.2.2 ∉ B ∧
    ∀ z, z ≠ e → z ≠ rev e → Cross w z → lost z →
      u z.1 + u z.2.2.1 ∈ A ∨ t z.2.1 + t z.2.2.2 ∈ B

theorem sparse_zero [Infinite K] (hd : 0 < d) (hc : c ≤ 2*d)
    (hu : Function.Injective u) (ht : Function.Injective t) (hw : Function.Injective w)
    (ind : SixColumn.Independent t) (cap : Caps a d J) (sy : Extract.Symm J)
    {lost : Index a d → Prop} (cov : Covered u t w lost)
    (off : ∀ z, Cross w z → ¬lost z →
      Extract.val J (t z.2.1) (u z.1) (t z.2.2.2) (u z.2.2.1) = 0) : J = 0 := by
  apply descent u t (disk K w) hu
    (fun {_} => section_zero w hw hd hc u t hu ht ind) J cap sy
  have nz (z : Index a d) (ne : weight u t w J z ≠ 0) : Cross w z ∧ lost z := by
    obtain ⟨i,x,j,y⟩ := z
    by_cases ij : i = j
    · simp [weight,ij,CharTwo.add_self_eq_zero] at ne
    by_cases xy : x = y
    · simp [weight,xy,CharTwo.add_self_eq_zero] at ne
    have hit : alt w i j x y := by
      by_contra bad
      simp [weight,disk_free w i j x y xy,bit,bad] at ne
    have cross : Cross w (i,x,j,y) := ⟨ij,xy,hit⟩
    refine ⟨cross,?_⟩
    by_contra miss
    exact ne (mul_eq_zero_of_right _ (off _ cross miss))
  intro i j ij x y
  let e : Index a d := (i,x,j,y)
  by_cases xy : x=y
  · simp [xy,CharTwo.add_self_eq_zero]
  have eq : weight u t w J e = 0 := by
    by_contra bad
    obtain ⟨cross,lost⟩ := nz e bad
    obtain ⟨A,B,ha,hb,hm,na,nb,rest⟩ := cov e cross lost
    exact bad (isolate _ _ _ _ _ (vanish u t w J hu ht hw cap) e (rev e)
      (hu.ne ij) (ht.ne xy) A B ha hb hm na nb
      (fun z h k ne => rest z h k (nz z ne).1 (nz z ne).2))
  have diff : u i + u j ≠ 0 := by rw [← CharTwo.sub_eq_add];exact sub_ne_zero.mpr (hu.ne ij)
  have clean := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (lagrangeWeight_ne_zero hu i) (lagrangeWeight_ne_zero ht x)) (lagrangeWeight_ne_zero hu j))
    (lagrangeWeight_ne_zero ht y)) diff
  refine (mul_eq_zero.mp ?_).resolve_left clean
  dsimp only [weight,e] at eq
  rw [← eq]
  ring
#print axioms sparse_zero
end
end Harborth.SplitAll.Loss
