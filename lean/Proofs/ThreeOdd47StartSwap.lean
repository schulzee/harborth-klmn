import ThreeOdd47StartSym
import ThreeOdd47SwapStart
namespace Harborth.ThreeOdd47.Slot
open MvPolynomial Swap
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}

theorem direct_prepared (hs : Lift G S) (hz : ordered G S.direct = 0)
    (hd : diag S.direct = 0) : Prepared G S := by
  refine ⟨Or.inl hs,?_,start_direct (Or.inl hs) hz hd,?_⟩
  · rw [← direct_sum,map_add,hz,ordered_rev G _ hz,add_zero]
  let T : System b a := ⟨tail S.B,tail S.A⟩
  have eq : T.direct = poly (rev S.direct) := by
    rw [System.direct,System.direct,rev_add,rev_rev,map_add,poly_rev,add_comm]
    rfl
  apply startY (T:=T)
  · rw [System.r,System.r,map_add,add_comm]; rfl
  apply start_direct (Or.inl (Swap.lift hs))
  · rw [eq]; exact vanish G _ (ordered_rev G _ hz)
  rw [eq,← poly_diag,diag_rev,hd,map_zero]

theorem swap_directed (h : S.J ∈ directed a b) : poly S.J ∈ directed b a := by
  have h' : rev S.J ∈ directed a b := by rwa [rev_J]
  have z := span_rev (Q:=fun i j s t => i+s < 2*a ∧ j+t < 2*b ∧ j+s < a+b ∧ i+t < a+b-1)
    h (by intros; omega)
  rw [rev_J] at z
  apply span_poly (span_both h z)
  intros; omega

theorem sym_prepared (hs : Lift G S ∨ Central G S) (z : S.B.r 0 = 0)
    (hz : ordered G S.J = 0) (hd : S.J ∈ directed a b) : Prepared G S := by
  have hm : M G (wz*S.direct*rev S.direct) = 0 := by
    rcases hs with h|h
    · apply mixed_iso h h; rw [z,mul_zero,map_zero]
    exact central_iso h
  refine ⟨hs,hz,start_sym hs hz hd hm,?_⟩
  obtain ⟨T,ht,he,hi⟩ : ∃ T : System b a, (Lift (graph G) T ∨ Central (graph G) T) ∧
      T.r 0 = poly (S.r 0) ∧ M (graph G) (wz*T.direct*rev T.direct) = 0 := by
    rcases hs with h|h
    · have u := Swap.lift h
      refine ⟨_,Or.inl u,?_,mixed_iso u u ?_⟩
      · rw [System.r,System.r,map_add,add_comm]; rfl
      · simp [tail,z]
    · have u := Swap.central h
      refine ⟨_,Or.inr u,?_,central_iso u⟩
      rw [System.r,System.r,map_add]; rfl
  have eq : T.J = poly S.J := by rw [System.J,System.J,he,map_add,poly_rev]
  apply startY he
  apply start_sym ht _ _ hi
  · rw [eq]; exact vanish G _ hz
  · rw [eq]; exact swap_directed hd
#print axioms direct_prepared
#print axioms sym_prepared
end
end Harborth.ThreeOdd47.Slot
