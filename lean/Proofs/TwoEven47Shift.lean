import TwoEven47Recover
namespace Harborth.TwoEven47
open Even47 Even47.Cube Finset Module
noncomputable section
variable {a d j : ℕ}

def raiseX (i : Box a d (j+1)) : Box a d j :=
  (⟨i.1.val+1,by omega⟩,⟨i.2.1.val,by omega⟩,i.2.2)
def raiseY (i : Box a d (j+1)) : Box a d j :=
  (⟨i.1.val,by omega⟩,⟨i.2.1.val+1,by omega⟩,i.2.2)
def shift (a d j : ℕ) : Coef a d (j+1) →ₗ[K a d] Coef a d j where
  toFun f := ∑ i, (Pi.single (raiseX i) (f i) + Pi.single (raiseY i) (f i))
  map_add' := by
    intro f g
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply,Pi.single_add]
    abel
  map_smul' := by
    intro c f
    funext z
    simp [Finset.sum_apply,Pi.single_apply,mul_sum,mul_add,mul_ite]

theorem value_shift (f : Coef a d (j+1)) (p : A a) (q : A d) (z : K a d) :
    value (shift a d j f) p q z = (s p + u q)*value f p q z := by
  simp only [value,shift,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.add_apply,
    sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [add_mul,sum_add_distrib,Pi.single_apply,ite_mul,zero_mul,sum_ite_eq',
    mem_univ,if_true,raiseX,raiseY,pow_succ]
  ring

theorem sep_nodes (p : A a) (q : A d) : (s p + u q : K a d) ≠ 0 := by
  rw [Ne,CharTwo.add_eq_zero]
  intro h
  have e := node_injective h
  simp at e

theorem shift_inj : Function.Injective (shift a d j) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f h
  apply values_inj
  intro p q r
  refine (mul_eq_zero.mp ?_).resolve_left (sep_nodes p q)
  rw [← value_shift,h]
  simp [value]

theorem support_shift {f : Coef a d (j+1)} {G : B1 a d}
    (h : shift a d j f ∈ supported G j) : f ∈ supported G (j+1) := by
  intro p q r e g m
  have eq := h p q r e g m
  rw [value_shift] at eq
  exact (mul_eq_zero.mp eq).resolve_left (sep_nodes p q)

theorem shift_localA {n : ℕ} {B : Table a d n} {c : Fin n} {f : Coef a d (j+1)}
    (h : shift a d j f ∈ localA B j c) : f ∈ localA B (j+1) c := by
  refine ⟨support_shift h.1,recoverA ?_⟩
  intro p q
  have e := vanA h.2 p q
  rw [value_shift] at e
  exact (mul_eq_zero.mp e).resolve_left (sep_nodes p q)

theorem shift_localB {n : ℕ} {B : Table a d n} {c : Fin n} {f : Coef a d (j+1)}
    (h : shift a d j f ∈ localB B j c) : f ∈ localB B (j+1) c := by
  refine ⟨support_shift h.1,recoverB ?_⟩
  intro p q
  have e := vanB h.2 p q
  rw [value_shift] at e
  exact (mul_eq_zero.mp e).resolve_left (sep_nodes p q)

#print axioms shift_inj
#print axioms shift_localA
#print axioms shift_localB
end
end Harborth.TwoEven47


namespace Harborth.TwoEven47
open Even47 Even47.Cube Finset Module LinearMap
noncomputable section
variable {a d j : ℕ}
abbrev Trace (a d j : ℕ) := Fin ((a-j)+(d-j)-1) × Fin (a+d)
def collapse (i : Box a d j) : Trace a d j :=
  (⟨i.1.val+i.2.1.val,by omega⟩,i.2.2)

def traceMap (a d j : ℕ) : Coef a d j →ₗ[K a d] (Trace a d j → K a d) where
  toFun f := ∑ i, Pi.single (collapse i) (f i)
  map_add' := by intros; simp [Pi.single_add,sum_add_distrib]
  map_smul' := by intros; funext z; simp [Finset.sum_apply,Pi.single_apply,mul_sum,mul_ite]

theorem trace_single (i : Box a d j) (x : K a d) :
    traceMap a d j (Pi.single i x) = Pi.single (collapse i) x := by
  change ∑ r : Box a d j, (Pi.single (collapse r) ((Pi.single i x : Coef a d j) r) : Trace a d j → K a d) = _
  rw [sum_eq_single i]
  · simp
  · intro r _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem trace_surj (hj : j < min a d) : Function.Surjective (traceMap a d j) := by
  have hc : Function.Surjective (collapse (a:=a) (d:=d) (j:=j)) := by
    rintro ⟨t,r⟩
    refine ⟨(⟨min t.val (a-j-1),by omega⟩,⟨t.val-(a-j-1),by omega⟩,r),?_⟩
    apply Prod.ext
    · apply Fin.ext
      simp only [collapse]
      omega
    · rfl
  choose v hv using hc
  intro g
  refine ⟨∑ r, Pi.single (v r) (g r),?_⟩
  simp only [map_sum,trace_single,hv]
  funext r
  simp [Finset.sum_apply,Pi.single_apply]

theorem trace_shift (f : Coef a d (j+1)) : traceMap a d j (shift a d j f) = 0 := by
  change traceMap a d j (∑ i, (Pi.single (raiseX i) (f i) + Pi.single (raiseY i) (f i))) = _
  simp only [map_sum,map_add,trace_single]
  refine sum_eq_zero fun i _ => ?_
  have e : collapse (raiseX i) = collapse (raiseY i) := by
    apply Prod.ext
    · apply Fin.ext
      simp only [collapse,raiseX,raiseY]
      omega
    · rfl
  rw [e]
  funext r
  rw [Pi.add_apply,CharTwo.add_self_eq_zero,Pi.zero_apply]

theorem division (hj : j < min a d) :
    LinearMap.ker (traceMap a d j) = LinearMap.range (shift a d j) := by
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨f,rfl⟩
    exact trace_shift f
  · rw [finrank_range_of_inj shift_inj]
    have h := (traceMap a d j).finrank_range_add_finrank_ker
    rw [range_eq_top.mpr (trace_surj hj),finrank_top] at h
    have e : Fintype.card (Trace a d j) + Fintype.card (Box a d (j+1)) =
        Fintype.card (Box a d j) := by
      simp only [Trace,Box,Fintype.card_prod,Fintype.card_fin,← mul_assoc,← add_mul]
      congr 1
      have ha : a-j = (a-(j+1))+1 := by omega
      have hd : d-j = (d-(j+1))+1 := by omega
      rw [ha,hd,show a-(j+1)+1+(d-(j+1)+1)-1 = a-(j+1)+(d-(j+1))+1 by omega]
      ring
    rw [finrank_pi,finrank_pi,← e] at h
    rw [finrank_pi]
    omega

#print axioms division
end
end Harborth.TwoEven47
