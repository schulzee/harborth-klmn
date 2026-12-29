import SplitAllFinish
import EvenTranslateCombination
namespace Harborth.EvenStage.Cluster
open Harborth.Paper1 Harborth.SplitAll OrderOne.Shift BundleAll Polynomial
open Finset hiding val
noncomputable section
variable {K : Type} [Field K] {m n A p b t : ℕ}
set_option maxHeartbeats 1800000

theorem shift_only [CharP K 2] (A : Array4 K m n) (ne : A ≠ 0)
    (φ : K →+* Fr K) :
    ∃ (B : Array4 K m n) (N : ℕ) (r : Fr K) (F : K → K → K → K → K[X]),
      B ≠ 0 ∧ (∀ i j k l, B i j k l ≠ 0 → Source A i j k l) ∧
      (∀ x y z w, val B x y z w = (F x y z w).coeff N) ∧
      (∀ x y z w, φ x = OrderOne.Shift.base x + inc X → φ y = OrderOne.Shift.base y + inc X →
        φ z = OrderOne.Shift.base z → φ w = OrderOne.Shift.base w → inc (F x y z w) = r * φ (val A x y z w)) := by
  let Y : Array4 (Fr K) m n := fun i j k l => φ (A i j k l)
  have ny : Y ≠ 0 := by
    intro e
    apply ne
    funext i j k l
    apply φ.injective
    change Y i j k l = φ 0
    rw [e,map_zero]; rfl
  obtain ⟨C₀,r,hc,h⟩ := clear_family Y ny
  obtain ⟨N,nz,bd⟩ := max_coeff (action_ne hc)
  refine ⟨extract (action C₀) N,N,r,Lifted (action C₀),nz,
    ?_,extract_val _ _,?_⟩
  · intro i j k l e
    obtain ⟨m',n',c,d,src,deg,t⟩ := hit bd e
    refine ⟨m',n',c,d,?_,deg,t⟩
    intro f hf
    obtain ⟨p,q,eq,le,u⟩ := src f hf
    refine ⟨p,q,eq,le,fun z => u (inc_inj ?_)⟩
    rw [h];simp [Y,z]
  · intro x y z w hx hy hz hw
    unfold Lifted
    rw [action_eval]
    simp only [val,map_sum,map_mul,map_pow,map_add,Finset.mul_sum,hx,hy,hz,hw]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [h i j k l]; unfold Y
    simp only [OrderOne.Shift.base,RingHom.coe_comp,Function.comp_apply,mul_assoc]


def onlyPeak (J : Array4 K m n) (h : I m) : Array4 K n m :=
  fun i j k l => if k = h then J k l i j else 0

lemma onlyEval {J : Array4 K m n} {h : I m} (sub : ∀ i j k l, J k l i j ≠ 0 → k = h)
    (x y z : K) : val (switch J) x z 1 y = face J h x y z := by
  simp only [val,switch,one_pow,mul_one,face_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_eq_single_of_mem h (mem_univ _)]
  · exact sum_congr rfl fun _ _ => by ring
  intro k _ ne
  refine sum_eq_zero fun l _ => ?_
  have eq : J k l i j = 0 := by by_contra nz;exact ne (sub i j k l nz)
  rw [eq,zero_mul,zero_mul,zero_mul]

theorem shift_face [CharP K 2] {J : Array4 K m n} {h : I m} (top : Peak J h)
    (cap : FaceCap J h A p b) (div : ∀ y u v, J h y u v ≠ 0 → t ≤ u.val)
    (φ : K →+* Fr K) :
    ∃ (B : Array4 K m n) (N : ℕ) (r : Fr K) (F : K → K → K → K[X]),
      Peak B h ∧ FaceCap B h (A-t) p b ∧
      (∀ x y z, face B h x y z = (F x y z).coeff N) ∧
      (∀ x y z, φ x = OrderOne.Shift.base x + inc X → φ z = OrderOne.Shift.base z + inc X →
        φ y = OrderOne.Shift.base y → inc (F x y z) = r * φ (face J h x y z)) := by
  have ne : onlyPeak J h ≠ 0 := by
    intro e
    obtain ⟨l,i,j,nz⟩ := top.nz
    exact nz (by simpa [onlyPeak] using congrFun (congrFun (congrFun (congrFun e i) j) h) l)
  obtain ⟨B,N,r,F,nz,src,evalB,act⟩ := shift_only _ ne φ
  have orig' (i j k l) (ne : onlyPeak J h i j k l ≠ 0) : k = h ∧ J h l i j ≠ 0 := by
    unfold onlyPeak at ne;split at ne
    next e => exact ⟨e,by rwa [← e]⟩
    contradiction
  have lim (i j k l) (ne : B i j k l ≠ 0) :
      k = h ∧ i.val ≤ A-t ∧ l.val ≤ p ∧ j.val ≤ b := by
    obtain ⟨_,⟨u,v,eq,le,n⟩,high⟩ := SliceHit.extract (t:=t) (src i j k l ne) (by
      rintro w ⟨u,v,eq,_,n⟩
      have := div _ _ _ (orig' _ _ _ _ n).2;omega)
    have := cap _ _ _ (orig' _ _ _ _ n).2
    exact ⟨(orig' _ _ _ _ n).1,by omega,by omega,by omega⟩
  refine ⟨switch B,N,r,fun x y z => F x z 1 y,⟨?_,?_⟩,fun l i j ne => (lim i j h l ne).2,?_,?_⟩
  · exact fun k l i j n => le_of_eq (congrArg Fin.val (lim i j k l n).1)
  · obtain ⟨k,q⟩ := peak (switch_ne nz)
    obtain ⟨l,i,j,n⟩ := q.nz
    exact ⟨l,i,j,by rwa [← (lim i j k l n).1]⟩
  · intro x y z
    rw [← onlyEval (J:=switch B) (fun i j k l n => (lim i j k l n).1)]
    exact evalB _ _ _ _
  intro x y z hx hz hy
  rw [act x z 1 y hx hz (by simp) hy]
  have e : val (onlyPeak J h) x z 1 y = face J h x y z := by
    have eq := onlyEval (J:=switch (onlyPeak J h)) (h:=h) (fun i j k l n => (orig' i j k l n).1) x y z
    exact eq.trans (by simp only [face_sum,switch,onlyPeak,if_true])
  rw [e]

#print axioms shift_face
end
end Harborth.EvenStage.Cluster
