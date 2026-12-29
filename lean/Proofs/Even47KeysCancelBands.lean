import Even47KeysCancelMix
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Limits
noncomputable section
variable {a d c t i j α β : ℕ} {D : B1 a d} {ha : 0 < a} {X : Slot a d}
set_option maxHeartbeats 1300000

def cGrid (ha : 0 < a) (f : col D c) : Slot a d :=
  fun _ r b y => colVal ha f (s r) (s y) (u b)
def rGrid (ha : 0 < a) (f : row D t) : Slot a d :=
  fun k _ b y => rowVal ha f (u k) (s y) (u b)

theorem cGrid_high (ha : 0 < a) (x : Level a d) (f : col D x.val) :
    bandSlot a d (d-1+c) (highC ha f) = if c=x.val then cGrid ha f else 0 := by
  have cap := mem_Icc.mp x.property
  have ev := recover_power (u_injective (a:=a) (d:=d)) (d-1+c)
    (by omega : d-1+x.val < 2*d)
  simp only [Nat.add_right_inj] at ev
  funext k r b y
  simp only [bandSlot,LinearMap.coe_mk,AddHom.coe_mk,band,highC,← mul_assoc,← sum_mul,ev]
  split <;> simp [cGrid]

theorem rGrid_high (ha : 0 < a) (x : Level a d) (f : row D x.val) :
    rowBandSlot a d (a-1+t) (highR ha f) = if t=x.val then rGrid ha f else 0 := by
  have cap := mem_Icc.mp x.property
  have ev := recover_power (s_injective (a:=a) (d:=d)) (a-1+t)
    (by omega : a-1+x.val < 2*a)
  simp only [Nat.add_right_inj] at ev
  funext k r b y
  simp only [rowBandSlot,LinearMap.coe_mk,AddHom.coe_mk,highR,← mul_assoc,← sum_mul,ev]
  split <;> simp [rGrid]

theorem cGrid_low (hc : 0 < c) (h : X ∈ spanOf (fun z => z.u < d)) :
    bandSlot a d (d-1+c) X = 0 := by
  induction h using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨z,hz,rfl⟩ := hz
    rw [bandSlot_mono (by omega),if_neg (by omega)]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add,hx,hy,zero_add]
  | smul k y _ hy => rw [map_smul,hy,smul_zero]

theorem rGrid_low (ht : 0 < t) (h : X ∈ spanOf (fun z => z.s < a)) :
    rowBandSlot a d (a-1+t) X = 0 := by
  induction h using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨z,hz,rfl⟩ := hz
    rw [rowBandSlot_mono (by omega),if_neg (by omega)]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add,hx,hy,zero_add]
  | smul k y _ hy => rw [map_smul,hy,smul_zero]

theorem cGrid_mem (hx : X ∈ W D ha) (hc : 0 < c) :
    bandSlot a d (d-1+c) X ∈ Submodule.span (K a d) (Set.range (cGrid ha (D:=D) (c:=c))) := by
  induction hx using Submodule.span_induction with
  | mem _ hz =>
    change Atom D ha _ at hz
    cases hz with
    | colL x f =>
      rw [cGrid_high]
      split
      · next e => subst c;exact Submodule.subset_span ⟨f,rfl⟩
      · exact Submodule.zero_mem _
    | box z =>
      rw [cGrid_low hc (base_in z (by simp only;omega))];exact Submodule.zero_mem _
    | rowL x f =>
      rw [cGrid_low hc (highR_in ha f (by intros;simp only;omega))];exact Submodule.zero_mem _
    | colR x f =>
      rw [cGrid_low hc (rev_span (highC_in ha f (by intros;simp only [Powers.flip];omega)))]
      exact Submodule.zero_mem _
    | rowR x f =>
      rw [cGrid_low hc (rev_span (highR_in ha f (by intros;simp only [Powers.flip];omega)))]
      exact Submodule.zero_mem _
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add];exact Submodule.add_mem _ hx hy
  | smul k y _ hy => rw [map_smul];exact Submodule.smul_mem _ _ hy

theorem rGrid_mem (hx : X ∈ W D ha) (ht : 0 < t) :
    rowBandSlot a d (a-1+t) X ∈ Submodule.span (K a d) (Set.range (rGrid ha (D:=D) (t:=t))) := by
  induction hx using Submodule.span_induction with
  | mem _ hz =>
    change Atom D ha _ at hz
    cases hz with
    | rowL x f =>
      rw [rGrid_high]
      split
      · next e => subst t;exact Submodule.subset_span ⟨f,rfl⟩
      · exact Submodule.zero_mem _
    | box z =>
      rw [rGrid_low ht (base_in z (by simp only;omega))];exact Submodule.zero_mem _
    | colL x f =>
      rw [rGrid_low ht (highC_in ha f (by intros;simp only;omega))];exact Submodule.zero_mem _
    | colR x f =>
      rw [rGrid_low ht (rev_span (highC_in ha f (by intros;simp only [Powers.flip];omega)))]
      exact Submodule.zero_mem _
    | rowR x f =>
      rw [rGrid_low ht (rev_span (highR_in ha f (by intros;simp only [Powers.flip];omega)))]
      exact Submodule.zero_mem _
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add];exact Submodule.add_mem _ hx hy
  | smul k y _ hy => rw [map_smul];exact Submodule.smul_mem _ _ hy

#print axioms cGrid_mem
#print axioms rGrid_mem
end
end Harborth.Even47.Ordered
