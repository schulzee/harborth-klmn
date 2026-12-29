import TwoEven47StartEdgeBase
namespace Harborth.TwoEven47.Inject
open Harborth.Even47
open Harborth.Even47.Ordered (mon_mem spanOf)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b} {D : Poly a b} {U V : Tail a b}
set_option maxHeartbeats 320000

theorem edge_free (h : D ∈ edgeSpace G) {s t : ℕ} (hs : s<a) (ht : t<b) (x y : ℕ) :
    M G (mono x y s t * D) = 0 := by
  obtain ⟨P,hP,Q,hQ,rfl⟩ := Submodule.mem_sup.mp h
  rw [mul_add,map_add]
  have f : M G (mono x y s t * P) = 0 := by
    apply free_target
    exact span_mul (mono_mem (x:=x) (y:=y) (s:=s) (t:=t) (P:=fun _ _ u v => u<a ∧ v<b) ⟨hs,ht⟩) hP (by intros;omega)
  rw [f,zero_add]
  change Positive.M G (tab _) = _
  rw [map_mul tab,tab_mono]
  have q : tab Q ∈ weakA G := hQ
  refine Positive.product_free _ (mon_mem ⟨y,x,t,s⟩ (P:=fun f => f.y<a ∧ f.v<b) ⟨hs,ht⟩)
    (show tab Q ∈ Grid.ASpace a b from q.1) ?_
  simp only [Path.short,Grid.fringeA]; intros;omega

theorem edge_step (h : D ∈ edgeSpace G) {x y s t : ℕ}
    (hx : x+1<a) (hy : y<b) (hs : s+1<a) (ht : t≤b) :
    M G (mono (x+1) y s t * D) = M G (mono x y (s+1) t * D) := by
  by_cases z : t<b
  · rw [edge_free h (by omega) z,edge_free h hs z]
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  have h' := edge_wz h (by omega : x<a) hy hs (by omega : q<b)
  rw [show wz * D * mono x y s q =
      (mono (x+1) y s (q+1) * D + mono x y (s+1) (q+1) * D) +
      (mono (x+1) (y+1) s q * D + mono x (y+1) (s+1) q * D) by
        simp only [mono,wz,pow_succ];ring,
    map_add,map_add,map_add,edge_free h (by omega : s<a) (by omega : q<b),
    edge_free h hs (by omega : q<b),add_zero,add_zero] at h'
  exact CharTwo.add_eq_zero.mp h'

theorem edge_move (h : D ∈ edgeSpace G) {y t : ℕ} (hy : y<b) (ht : t≤b)
    (x s n : ℕ) (hx : x+n<a) (hs : s+n<a) :
    M G (mono (x+n) y s t * D) = M G (mono x y (s+n) t * D) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc,edge_step (x:=x+n) h hx hy (show s+1<a by omega) ht,
      ih (s+1) (by omega) (by omega),show s+1+n = s+n.succ by omega]

theorem edge_left (h : D + U.r 0 ∈ edgeSpace G) :
    ∀ e < a, ∀ g < a, ∀ h ≤ b, ∀ y < b,
    M G ((mono e y g h + mono g y e h) * D) = M G ((mono e y g h + mono g y e h) * U.r 0) := by
  intro e he g hg t ht y hy
  apply CharTwo.add_eq_zero.mp
  rw [← map_add,← mul_add,add_mul,map_add,CharTwo.add_eq_zero]
  rcases le_total g e with l|l
  · simpa [Nat.add_sub_of_le l] using edge_move h hy ht g g (e-g) (by omega) (by omega)
  · symm
    simpa [Nat.add_sub_of_le l] using edge_move h hy ht e e (g-e) (by omega) (by omega)

theorem edge_right (G : B1 a b) {D : Poly a b} {V : Tail a b}
    (h' : rev D + V.r 0 ∈ span a b (fun _ _ s t => s<a ∧ t<b)) :
    ∀ e < a, ∀ g < a, ∀ h ≤ b, ∀ y < b,
    M G ((mono e h g y + mono g h e y) * rev D) = M G ((mono e h g y + mono g h e y) * V.r 0) := by
  intro e he g hg h _ y hy
  apply CharTwo.add_eq_zero.mp
  rw [← map_add,← mul_add]
  apply free_target
  exact span_mul (Submodule.add_mem _ (mono_mem (P:=fun _ _ u v => u<a ∧ v<b) ⟨hg,hy⟩)
    (mono_mem ⟨he,hy⟩)) h' (by intros; omega)

#print axioms edge_left
#print axioms edge_right
end
end Harborth.TwoEven47.Inject
