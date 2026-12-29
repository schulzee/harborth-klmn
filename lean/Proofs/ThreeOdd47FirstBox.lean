import ThreeOdd47FirstDirect
namespace Harborth.ThreeOdd47.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b r j m n u v' : ℕ} {G : B1 a b 1} {S : System a b}
variable {f g : Poly a b}

def rectB (m n u v : ℕ) : Pred := fun x y s t => x≤ m ∧ y≤n ∧ s≤u ∧ t≤v

theorem remove (h : f ∈ span a b (rectB m n u v')) (d : wz ∣ f) :
    ∃ g ∈ span a b (fun x y s t => x< m ∧ y< n ∧ s<u ∧ t<v'), f = wz * g := by
  obtain ⟨g,rfl⟩ := d
  refine ⟨g,span_iff.mpr ?_,rfl⟩
  intro l hl
  exact ⟨quotient_bound h l hl 0 m (fun _ k => k.1),
    quotient_bound h l hl 1 n (fun _ k => k.2.1),
    quotient_bound h l hl 2 u (fun _ k => k.2.2.1),
    quotient_bound h l hl 3 v' (fun _ k => k.2.2.2)⟩

theorem test_next {T : Tail a b} {P : ℕ → Pred}
    (van : ∀ l E, E ∈ span a b (P l) → M G (wz * T.r l * E) = 0)
    (h : f ∈ span a b (rectB m n u v')) (d : wz ∣ f)
    (k : ∀ l ≥ r, ∀ x y s t, x< m → y< n → s<u → t<v' → P (l+1) (l-r+x) (l+y) s t) :
    M G (next T r * f) = 0 := by
  obtain ⟨g,z,rfl⟩ := remove h d
  simp only [next,sum_mul,map_sum,smul_mul_assoc,map_nsmul]
  refine sum_eq_zero fun l hl => ?_
  have w := van (l+1) _ (shift_mem (x:=l-r) (y:=l) (s:=0) (t:=0) z
    (by rintro x y s t ⟨p,q,w,e⟩; simpa using k l (mem_Ico.mp hl).1 x y s t p q w e))
  rw [show mono (l-r) l 0 0 * T.r (l+1) * (wz*g) =
    wz * T.r (l+1) * (mono (l-r) l 0 0 * g) by ac_rfl,w,nsmul_zero]

theorem test_shift_A (h : f ∈ span a b (rectB a (b+1) a b)) (d : wz ∣ f)
    (L : Lift G S) (r : ℕ) : M G (shift S.A r * f) = 0 := by
  obtain ⟨g,z,rfl⟩ := remove h d
  have w (l k : ℕ) (e : k ≤ l) : M G (mono k l 0 0 * S.A.r l * (wz*g)) = 0 := by
    rw [show mono k l 0 0 * S.A.r l * (wz*g) =
      wz * S.A.r l * (mono k l 0 0 * g) by ac_rfl]
    apply L.vanA
    apply shift_mem z
    unfold testA; intros; omega
  by_cases m : r=0
  · simpa [m,mono] using w 0 0 le_rfl
  simp only [shift,if_neg m,sum_mul,map_sum,smul_mul_assoc,map_nsmul]
  exact sum_eq_zero fun l _ => by rw [w l _ (by omega),nsmul_zero]

#print axioms test_next
end
end Harborth.ThreeOdd47.Slot.First
