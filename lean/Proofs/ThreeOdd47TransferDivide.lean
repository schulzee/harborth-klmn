import ThreeOdd47TransferTests

/-! R96 Proposition 10.1. Central system construction and descent. -/
namespace Harborth.ThreeOdd47.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

variable {G : B1 a b 1} {S : System a b}

def quot (f : Poly a b) := (divisible f).choose

theorem quot_eq (f : Poly a b) : wz * quot f = f + low f :=
  (divisible f).choose_spec.symm

theorem quot_zero : quot (0 : Poly a b) = 0 := by
  apply mul_left_cancel₀ wz_ne
  simp [quot_eq,low]

def divided (S : System a b) : System a b where
  A := {
    e := fun i => quot (S.r i) + v * quot (S.r (i+1))
    r := fun i => quot (S.r i)
    recurs := by intro i; rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
    finite := by
      obtain ⟨n,h⟩ := finite S
      exact ⟨n,fun i hi => by rw [h i hi,quot_zero]⟩ }
  B := {
    e := fun _ => 0
    r := fun _ => 0
    recurs := by simp
    finite := ⟨0,fun _ _ => rfl⟩ }

theorem divided_eq (S : System a b) (i : ℕ) :
    wz * (divided S).A.e i = e S i + low (S.r i) + v * low (S.r (i+1)) := by
  change wz * (quot (S.r i) + v * quot (S.r (i+1))) = _
  rw [mul_add,quot_eq,mul_left_comm wz v,quot_eq,mul_add]
  conv_lhs => enter [1,1]; rw [recurs S i]
  rw [← add_assoc,add_right_comm (e S i),add_assoc (e S i + _),
    CharTwo.add_self_eq_zero,add_zero]

theorem v_shift (h : f ∈ span a b P)
    (k : ∀ x y s t, P x y s t → Q x y (1+s) (1+t)) : v * f ∈ span a b Q := by
  rw [show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
  apply span_map (LinearMap.mul (K a b) _ (mono 0 0 1 1)) h
  intro x y s t p
  change mono 0 0 1 1 * mono x y s t ∈ _
  rw [mono_mul,zero_add,zero_add]
  exact mono_mem (k _ _ _ _ p)

theorem divided_central (ha : 2 ≤ a) (hb : 2 ≤ b) (H : Lift G S ∨ Central G S)
    (hx : xi ∣ S.J) (hy : eta ∣ S.J)
    (hX : PositiveX G S) (hY : PositiveY G S) : Central G (divided S) := by
  have low' := low_mem ha hb H hx hy
  refine ⟨?_,fun _ => rfl,?_⟩
  · intro i
    have src (j : ℕ) : quot (S.r j) ∈ span a b (fun x y _ _ => x+j < a ∧ y+j < b) := by
      have h : wz * quot (S.r j) ∈ span a b (fun x y _ _ => x+j ≤ a ∧ y+j ≤ b) := by
        rw [quot_eq]
        refine Submodule.add_mem _ (span_mono ?_ (r_mem H j)) (span_mono ?_ (low' j))
        · unfold shape; intros; omega
        · unfold trim; intros; omega
      apply span_iff.mpr
      intro m hm
      have x := quotient_bound h m hm 0 (a-j) (by intros; omega)
      have y := quotient_bound h m hm 1 (b-j) (by intros; omega)
      omega
    have h : (divided S).A.e i ∈ span a b (fun x y _ _ => x+i < a ∧ y+i < b) :=
      Submodule.add_mem _ (src i) (v_shift (src (i+1)) (by intros; omega))
    have k : wz * (divided S).A.e i ∈ span a b (fun _ _ s t => s ≤ a ∧ t ≤ b) := by
      rw [divided_eq]
      refine Submodule.add_mem _ (Submodule.add_mem _ (span_mono ?_ (e_mem H i))
        (span_mono ?_ (low' i))) (v_shift (low' (i+1)) ?_)
      · intros; omega
      · unfold trim; intros; omega
      · unfold trim; intros; omega
    apply span_iff.mpr
    intro m hm
    exact ⟨(span_iff.mp h m hm).1,(span_iff.mp h m hm).2,
      quotient_bound k m hm 2 a (fun _ u => u.1),quotient_bound k m hm 3 b (fun _ u => u.2)⟩
  · intro i E hE
    change M G (wz * quot (S.r i) * E) = 0
    rw [quot_eq,add_mul,map_add,ordinary_test H hX hY i E hE,zero_add]
    exact free_target G (span_mul (low' i) hE (by unfold trim; intros; omega))

theorem double_dvd (hx : xi ∣ f) (hy : eta ∣ f) : wz ∣ f := by
  have px0 : px (a-1) f = 0 := by obtain ⟨g,rfl⟩ := hx; exact px_xi _ _
  have py0 : py (b-1) f = 0 := by obtain ⟨g,rfl⟩ := hy; exact py_eta _ _
  simpa only [low,px0,py0,map_zero,add_zero] using divisible f

theorem rev_twice (f : Poly a b) :
    rev (f + rev f) = f + rev f := by
  rw [rev,map_add,← rev,← rev,rev_rev,add_comm]

theorem rev_prod (f : Poly a b) : rev (wz*f) = wz * rev f := by
  rw [rev,map_mul,← rev,rev_wz]; rfl

theorem division (ha : 2 ≤ a) (hb : 2 ≤ b) (H : Lift G S ∨ Central G S)
    (hx : xi ∣ S.J) (hy : eta ∣ S.J)
    (hX : PositiveX G S) (hY : PositiveY G S) : Entry (Next G) S.J := by
  obtain ⟨g,hg⟩ := double_dvd hx hy
  have sym : rev g = g := by
    apply mul_left_cancel₀ wz_ne
    rw [← rev_prod,← hg,System.J,rev_twice]
  let c := g + (divided S).J
  refine ⟨g,hg,divided S,divided_central ha hb H hx hy hX hY,c,?_,?_,?_⟩
  · have l := low_mem ha hb H hx hy 0
    have h : wz*c ∈ span a b (fun x y s t => x ≤ a ∧ y ≤ b ∧ s ≤ a ∧ t ≤ b) := by
      have q : wz * (divided S).r 0 = S.r 0 + low (S.r 0) := by
        change wz * (quot (S.r 0) + 0) = _
        rw [add_zero,quot_eq]
      have id : wz*c = low (S.r 0) + rev (low (S.r 0)) := by
        rw [show c = g + (divided S).J from rfl,mul_add,← hg,System.J,System.J,
          mul_add,← rev_prod,q]
        simp only [rev,map_add]
        rw [add_add_add_comm (S.r 0) (low _),← add_assoc,CharTwo.add_self_eq_zero,zero_add]
      rw [id]
      exact Submodule.add_mem _ (span_mono (by unfold trim; intros; omega) l)
        (span_rev l (by unfold trim; intros; omega))
    apply span_iff.mpr
    intro m hm
    exact ⟨quotient_bound h m hm 0 a (fun _ u => u.1),
      quotient_bound h m hm 1 b (fun _ u => u.2.1),
      quotient_bound h m hm 2 a (fun _ u => u.2.2.1),
      quotient_bound h m hm 3 b (fun _ u => u.2.2.2)⟩
  · unfold c System.J
    rw [rev,map_add,← rev,sym,← rev,rev_twice]
  · unfold c
    rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero]

#print axioms division
end
end Harborth.ThreeOdd47.Slot.Transfer
