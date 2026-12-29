import NineQuot
import EightAcrossRules
import ParallelSmallOddSeries
namespace Harborth.EvenStage.Nine.Direction
open Finset Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {u : Ix → K} {O : Finset Ix}

def Supported (N : Mask) (U : Finset Ix) := ∀ i j, i ∉ U → N i j = false

def cut (N : Mask) (i : Ix) : Mask := fun p j => if p = i then N p j else false

lemma cut_supp (N : Mask) (i : Ix) : Supported (cut N i) {i} :=
  fun p j h => if_neg (by simpa using h)

lemma union {N M : Mask} {U V : Finset Ix} (h : Supported N U) (g : Supported M V) :
    Supported (diff N M) (U ∪ V) := by
  intro i j ne
  simp only [mem_union,not_or] at ne
  simp [diff,h i j ne.1,g i j ne.2]

lemma normalize (inj : Function.Injective u) (ho : O.card ≤ 1)
    (M : Mask) (U : Finset Ix) (g : Gauge M U O) :
    ∃ N, Supported N U ∧ (∀ Q, obs u M O 0 3 Q = obs u N O 0 3 Q) := by
  obtain ⟨a,b,h⟩ := g
  let N : Mask := fun i j => if i ∈ U then residual M a b i j else false
  refine ⟨N,fun _ _ t => if_neg t,?_⟩
  intro Q
  have z : obs u (diff M N) O 0 3 Q = 0 := by
    apply (obs_zero inj ho _ _).mpr
    intro r
    obtain ⟨x,y,e⟩ := raw_residual inj (diff M N) a b Q r (by decide : 0+(3-1)+2 ≤ 7)
    refine ⟨-x,-y,fun j hj => ?_⟩
    have t : raw u (residual (diff M N) a b) 0 Q r j = 0 := by
      refine sum_eq_zero fun i _ => ?_
      by_cases ij : i = j
      · subst i; simp [CharTwo.add_self_eq_zero]
      have v : residual (diff M N) a b i j = false := by
        simp only [residual,diff,N]
        split
        · cases M i j <;> cases a i <;> cases b j <;> decide
        · next hi => rw [h i j ij hi hj]; simp
      simp [v]
    rw [e] at t
    linear_combination t
  rw [obs_diff] at z
  exact eq_neg_of_add_eq_zero_left z |>.trans (by simp [CharTwo.neg_eq])

def sample (u : Ix → K) (Q : Fin 3 → K) (i : Ix) := ∑ e, Q e * u i ^ e.val
def constant (K : Type) [Field K] (i : Fin 3) : K := if i = 0 then 1 else 0
def w (u : Ix → K) (O : Finset Ix) (N : Mask) (t : Position) :=
  obs u N O 0 3 (constant K) (0,t)

omit [CharP K 2] in
lemma point {N : Mask} {i : Ix} (h : Supported N {i})
    (Q : Fin 3 → K) (r : Fin 2) (t : Position) :
    obs u N O 0 3 Q (r,t) = u i ^ r.val * sample u Q i * w u O N t := by
  have eq : raw u N 0 Q r = (u i ^ r.val * sample u Q i) • raw u N 0 (constant K) 0 := by
    funext j
    simp only [raw,Pi.smul_apply,smul_eq_mul]
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    by_cases ne : p = i
    · subst p
      simp [sample,constant,ite_mul]
      ring
    simp [h _ _ (by simpa using ne)]
  simp only [obs_apply,w,eq,map_smul,Pi.smul_apply,smul_eq_mul]

lemma split_pair {N : Mask} {i j : Ix} (ij : i ≠ j) (h : Supported N {i,j}) :
    N = diff (cut N i) (cut N j) := by
  funext p q
  by_cases a : p = i
  · subst p; simp [diff,cut,ij]
  by_cases b : p = j
  · subst p; simp [diff,cut,ij.symm]
  simp [diff,cut,a,b,h p q (by simp [a,b])]

omit [CharP K 2] in
lemma w_mem (F : Subfield K) (hu : ∀ i, u i ∈ F) (N : Mask) (t : Position) :
    w u O N t ∈ F := by
  exact obs_mem F hu N _ (by intro i; unfold constant; split <;> simp) _

end
end Harborth.EvenStage.Nine.Direction
