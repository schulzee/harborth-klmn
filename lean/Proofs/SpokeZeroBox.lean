import ParallelSmallOddSeries

/-! Encode the low radial coefficients as an array of terminal polynomials.
No symmetry assumption is needed for this coefficient extraction. -/
namespace Harborth.BasePaper.Spoke
open Harborth.ParallelSmallOdd Harborth.Paper1 Finset
noncomputable section
variable {I K : Type} [Fintype I] [Field K] {b h : ℕ}

abbrev Table (K : Type) (b h : ℕ) := Fin (h+1) → Fin (h+1) → Box K b

def unitTerm (a c : Fin (b+1)) (i j : Fin (h+1)) : Table K b h := fun x y =>
  if x = i ∧ y = j then monoBiv a c else 0

def readTerm (b h : ℕ) (r s x y : K) : Table K b h →ₗ[K] K where
  toFun A := ev _ r s (core A x y)
  map_add' := by
    intros
    simp only [core,series,Pi.add_apply,smul_add,sum_add_distrib,map_add]
  map_smul' := by
    intro t A
    simp only [core,series,Pi.smul_apply,RingHom.id_apply]
    rw [← map_smul]
    congr 1
    simp only [smul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
      rw [smul_comm _ t,smul_comm (_ ^ _) t]

lemma readTerm_unit (r s x y : K) (a c : Fin (b+1)) (i j : Fin (h+1)) :
    readTerm b h r s x y (unitTerm a c i j) =
      (r ^ a.val * x ^ i.val) * (s ^ c.val * y ^ j.val) := by
  have e : core (unitTerm (K:=K) a c i j) x y =
      x ^ i.val • y ^ j.val • monoBiv a c := by
    simp [core,series,unitTerm,ite_and,smul_ite]
  change ev _ r s (core _ x y) = _
  rw [e,map_smul,map_smul,ev_apply,evalBiv_monoBiv,smul_eq_mul,smul_eq_mul]
  ring

def collect (j : I → Fin (b+1)) (k : I → ℕ) (h : ℕ) (F : I → I → K) : Table K b h :=
  ∑ p, ∑ q, if t : k p ≤ h ∧ k q ≤ h then
    F p q • unitTerm (j p) (j q) ⟨k p,Nat.lt_succ_of_le t.1⟩ ⟨k q,Nat.lt_succ_of_le t.2⟩
    else 0

lemma readTerm_collect (j : I → Fin (b+1)) (k : I → ℕ) (F : I → I → K) (r s x y : K) :
    ev _ r s (core (collect j k h F) x y) =
      ∑ p, ∑ q, if k p ≤ h ∧ k q ≤ h then
        F p q * (r ^ (j p).val * x ^ k p) * (s ^ (j q).val * y ^ k q) else 0 := by
  change readTerm b h r s x y _ = _
  rw [collect,map_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun q _ => ?_
  split <;> simp [readTerm_unit,mul_assoc]

lemma collect_inj (j : I → Fin (b+1)) (k : I → ℕ)
    (inj : ∀ p q, j p = j q → k p = k q → p = q)
    (F : I → I → K) (z : ∀ i l, collect j k h F i l = 0) :
    ∀ p q, k p ≤ h → k q ≤ h → F p q = 0 := by
  classical
  intro p q hp hq
  let u : Fin (h+1) := ⟨k p,by omega⟩
  let v : Fin (h+1) := ⟨k q,by omega⟩
  have eq := congrFun (congrFun (z u v) (j p)) (j q)
  simp only [collect,Finset.sum_apply,Pi.zero_apply] at eq
  refine Eq.trans ?_ eq
  rw [sum_eq_single_of_mem p (mem_univ _)]
  · rw [sum_eq_single_of_mem q (mem_univ _)]
    · simp [hp,hq,unitTerm,u,v,monoBiv]
    · intro t _ ht
      split
      · simp only [Pi.smul_apply,unitTerm]
        split
        · rename_i a
          have ne : j q ≠ j t := fun h => ht (inj q t h (congrArg Fin.val a.2)).symm
          simp [monoBiv,ne]
        · simp
      · rfl
  · intro t _ ht
    refine sum_eq_zero fun w _ => ?_
    split
    · simp only [Pi.smul_apply,unitTerm]
      split
      · rename_i a
        have ne : j p ≠ j t := fun h => ht (inj p t h (congrArg Fin.val a.1)).symm
        simp [monoBiv,ne]
      · simp
    · rfl

#print axioms collect_inj
end
end Harborth.BasePaper.Spoke
