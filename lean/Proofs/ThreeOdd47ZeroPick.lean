import ThreeOdd47ZeroFold
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Module
open Harborth.Even47 (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)
theorem cutA_strip {P : Poly a b}
    (hp : P ∈ span a b (fun _ _ s t => t = 0)) :
    fold (leftK G) (P * mono 0 0 0 (2*b)) = cutA G P := by
  induction hp using Submodule.span_induction with
  | mem f m =>
    obtain ⟨i,j,k,l,hl,rfl⟩ := m
    change l = 0 at hl
    subst l
    rw [mono_mul]
    simpa using left_top G i j k
  | zero => simp
  | add _ _ _ _ u v => rw [add_mul,map_add,u,v,map_add]
  | smul c _ _ u => rw [smul_mul_assoc,map_smul,u,map_smul]

theorem cutA_free {P : Poly a b}
    (hp : P ∈ span a b (fun _ _ s t => t < 2*b)) :
    fold (leftK G) P = 0 :=
  fold_span hp fun _ _ _ _ h => freeT _ h (by intros; rfl)

theorem cutA_pick {P : Poly a b}
    (hp : P ∈ span a b (fun _ _ s t => t = 0)) {n : ℕ} (hn : n < 2*b) :
    fold (leftK G) (eta * P * mono 0 0 0 n) =
      if n+1=2*b then cutA G P else 0 := by
  have eq : (eta : Poly a b) = mono 0 1 0 0 + mono 0 0 0 1 := by simp [eta,mono]
  rw [eq,add_mul,add_mul,map_add]
  have aux (i j s t : ℕ) (h : t+n < 2*b) :
      fold (leftK G) (mono i j s t * P * mono 0 0 0 n) = 0 := by
    rw [mul_comm _ P,mul_assoc,mono_mul]
    apply cutA_free
    exact span_mul hp (mono_mem (P:=fun _ _ s t => t < 2*b) h)
      (by intros; omega)
  rw [aux _ _ _ _ (by omega),zero_add]
  split
  · rename_i e
    rw [mul_comm _ P,mul_assoc,mono_mul,show 1+n = 2*b by omega]
    exact cutA_strip G hp
  · exact aux _ _ _ _ (by omega)

#print axioms cutA_pick
theorem cutB_strip {P : Poly a b}
    (hp : P ∈ span a b (fun _ _ s t => s = 0)) :
    fold (rightK G) (P * mono 0 0 (2*a) 0) = cutB G P := by
  induction hp using Submodule.span_induction with
  | mem f m =>
    obtain ⟨i,j,l,k,hl,rfl⟩ := m
    change l = 0 at hl
    subst l
    rw [mono_mul]
    simpa using right_top G i j k
  | zero => simp
  | add _ _ _ _ u v => rw [add_mul,map_add,u,v,map_add]
  | smul c _ _ u => rw [smul_mul_assoc,map_smul,u,map_smul]

theorem cutB_free {P : Poly a b}
    (hp : P ∈ span a b (fun _ _ s t => s < 2*a)) :
    fold (rightK G) P = 0 :=
  fold_span hp fun _ _ _ _ h => freeS _ h (by intros; rfl)

theorem cutB_pick {P : Poly a b}
    (hp : P ∈ span a b (fun _ _ s t => s = 0)) {n : ℕ} (hn : n < 2*a) :
    fold (rightK G) (xi * P * mono 0 0 n 0) =
      if n+1=2*a then cutB G P else 0 := by
  have eq : (xi : Poly a b) = mono 1 0 0 0 + mono 0 0 1 0 := by simp [xi,mono]
  rw [eq,add_mul,add_mul,map_add]
  have aux (i j s t : ℕ) (h : s+n < 2*a) :
      fold (rightK G) (mono i j s t * P * mono 0 0 n 0) = 0 := by
    rw [mul_comm _ P,mul_assoc,mono_mul]
    apply cutB_free
    exact span_mul hp (mono_mem (P:=fun _ _ s t => s < 2*a) h)
      (by intros; omega)
  rw [aux _ _ _ _ (by omega),zero_add]
  split
  · rename_i e
    rw [mul_comm _ P,mul_assoc,mono_mul,show 1+n = 2*a by omega]
    exact cutB_strip G hp
  · exact aux _ _ _ _ (by omega)

#print axioms cutB_pick

end
end Harborth.ThreeOdd47.Slot.Lim
