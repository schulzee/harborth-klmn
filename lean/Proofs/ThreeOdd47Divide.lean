import ThreeOdd47Rank

/-! #270, §§14–15. One successful division preserves both crossing zeros
and symmetry. Repeating the step forces vanishing by total degree. -/
namespace Harborth.ThreeOdd47
open MvPolynomial
noncomputable section
variable {a h n : ℕ}

def flip : Fin 4 → Fin 4 := ![2,3,0,1]
def rev (f : Poly a h) : Poly a h := rename flip f
def wz : Poly a h := (X 0 + X 2)*(X 1 + X 3)

theorem rev_rev (f : Poly a h) : rev (rev f) = f := by
  have idf : flip ∘ flip = id := by decide
  rw [rev,rev,rename_rename,idf,rename_id_apply]

theorem rev_wz : rev (wz (a:=a) (h:=h)) = wz := by
  simp [rev,wz,rename_X,flip,add_comm]

theorem rev_at (f : Poly a h) (p q : Grid a h) : atPair p q (rev f) = atPair q p f := by
  have eq : ![x p.1, y p.2, x q.1, y q.2] ∘ flip =
      (![x q.1, y q.2, x p.1, y p.2] : Fin 4 → K a h) := by
    funext i; fin_cases i <;> rfl
  simp only [atPair,AlgHom.toLinearMap_apply,rev,aeval_rename,eq]

theorem wz_degree : 0 < totalDegree (wz (a:=a) (h:=h)) := by
  by_contra! e
  have eq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero e)
  have t := congrArg (aeval (![1,1,0,0] : Fin 4 → K a h)) eq
  have u := congrArg (aeval (![0,0,0,0] : Fin 4 → K a h)) eq
  simp [wz] at t u
  exact one_ne_zero (t.trans u.symm)

theorem wz_ne : (wz : Poly a h) ≠ 0 := by
  intro e
  have h := wz_degree (a:=a) (h:=h)
  simp [e] at h

variable (B : B1 a h n)

theorem wz_at (p q : Grid a h) (hr : p.1 ≠ q.1) (hc : p.2 ≠ q.2) :
    atPair p q wz ≠ 0 := by
  simp [atPair,wz,CharTwo.add_eq_zero,xin.eq_iff,yin.eq_iff,hr,hc]

theorem preserve (f : Poly a h) (hz : ordered B (wz * f) = 0) : ordered B f = 0 := by
  apply Prod.ext
  · funext z
    obtain ⟨r,g,_⟩ := (Finset.mem_filter.mp z.property).2
    have e : atPair z.val.1 z.val.2 (wz*f) = 0 := congrFun (congrArg Prod.fst hz) z
    rw [atPair,AlgHom.toLinearMap_apply,map_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (wz_at _ _ (ne_of_lt r) g)
  · funext z
    obtain ⟨r,g,_⟩ := (Finset.mem_filter.mp z.property).2
    have e : atPair z.val.2 z.val.1 (wz*f) = 0 := congrFun (congrArg Prod.snd hz) z
    rw [atPair,AlgHom.toLinearMap_apply,map_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (wz_at _ _ (ne_of_gt r) g.symm)

variable (S : Poly a h → Prop)
def Closed : Prop := ∀ f : Poly a h, S f → rev f = f → ordered B f = 0 →
    ∃ g : Poly a h, f = wz*g ∧ S g

theorem descent (c : Closed B S) (f : Poly a h) (hf : S f) (hr : rev f = f)
    (hz : ordered B f = 0) : f = 0 := by
  induction f using WellFounded.induction (measure (fun f : Poly a h => f.totalDegree)).wf with
  | h f ih =>
    obtain ⟨g,rfl,hg⟩ := c f hf hr hz
    by_cases z : g = 0
    · rw [z,mul_zero]
    have small : g.totalDegree < (wz*g).totalDegree := by
      rw [totalDegree_mul_of_isDomain wz_ne z]
      exact Nat.lt_add_of_pos_left wz_degree
    have symm : rev g = g := by
      apply mul_left_cancel₀ wz_ne
      rw [show rev (wz*g) = wz * rev g by rw [rev,map_mul,← rev,rev_wz]; rfl] at hr
      exact hr
    rw [ih g small hg symm (preserve B g hz),mul_zero]

#print axioms descent
end
end Harborth.ThreeOdd47
