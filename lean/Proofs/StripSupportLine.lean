import StripDefs

/-! #120, Lemma 1. On any line parallel to the Newton segment, the
two extreme terms survive multiplication without cancellation. -/
namespace Harborth.BasePaper.Pencil.Strip
open MvPolynomial Harborth.Collision Finset
noncomputable section
variable {K : Type} [Field K]

def Parallel (u v m n : Exp) :=
  ∃ k l : ℕ, ∀ i, n i + k * v i + l * u i = m i + k * u i + l * v i

lemma shift_back {J : Collision.Poly K} {u m : Exp} (h : coeff m (monomial u 1 * J) ≠ 0) :
    ∃ n, coeff n J ≠ 0 ∧ u+n = m := by
  rw [coeff_monomial_mul',one_mul] at h
  split at h
  · next le => exact ⟨_,h,add_tsub_cancel_of_le le⟩
  contradiction

lemma segment (J : Collision.Poly K) (u v : Exp) (i : Fin 4) (dir : v i < u i)
    (P R : Exp → Prop)
    (inside : ∀ m a b, Parallel u v m a → Parallel u v m b →
      a i ≤ m i → m i ≤ b i → P (v+a) → P (u+b) → R m)
    (stay : ∀ m, R m → P (u+m) ∧ P (v+m)) :
    Supported P ((monomial u 1 + monomial v 1) * J) ↔ Supported R J := by
  classical
  rw [add_mul]
  constructor
  · intro h m hm
    let S := J.support.filter (Parallel u v m)
    have mem (n) : n ∈ S ↔ coeff n J ≠ 0 ∧ Parallel u v m n := by
      simp [S,MvPolynomial.mem_support_iff]
    have mm : m ∈ S := (mem _).mpr ⟨hm,0,0,by simp⟩
    obtain ⟨a,ha,lo⟩ := exists_min_image S (fun n => n i) ⟨m,mm⟩
    obtain ⟨b,hb,hi⟩ := exists_max_image S (fun n => n i) ⟨m,mm⟩
    obtain ⟨za,pa⟩ := (mem a).mp ha
    obtain ⟨zb,pb⟩ := (mem b).mp hb
    refine inside m a b pa pb (lo m mm) (hi m mm) (h _ ?_) (h _ ?_)
    · have z : coeff (v+a) (monomial u 1 * J) = 0 := by
        by_contra nz
        obtain ⟨n,nn,e⟩ := shift_back nz
        have eq (j) : u j + n j = v j + a j := congrArg (fun x : Exp => x j) e
        obtain ⟨k,l,p⟩ := pa
        have le := lo n ((mem n).mpr ⟨nn,k,l+1,by
          intro j; simp only [Nat.add_mul,one_mul]; have := eq j; have := p j; omega⟩)
        have := eq i
        omega
      rw [coeff_add,z,coeff_monomial_mul,one_mul,zero_add]; exact za
    · have z : coeff (u+b) (monomial v 1 * J) = 0 := by
        by_contra nz
        obtain ⟨n,nn,e⟩ := shift_back nz
        have eq (j) : v j + n j = u j + b j := congrArg (fun x : Exp => x j) e
        obtain ⟨k,l,p⟩ := pb
        have le := hi n ((mem n).mpr ⟨nn,k+1,l,by
          intro j; simp only [Nat.add_mul,one_mul]; have := eq j; have := p j; omega⟩)
        have := eq i
        omega
      rw [coeff_add,z,coeff_monomial_mul,one_mul,add_zero]; exact zb
  intro h m hm
  rw [coeff_add] at hm
  by_cases z : coeff m (monomial u 1 * J) = 0
  · rw [z,zero_add] at hm
    obtain ⟨n,nz,rfl⟩ := shift_back hm
    exact (stay n (h n nz)).2
  obtain ⟨n,nz,rfl⟩ := shift_back z
  exact (stay n (h n nz)).1

#print axioms segment
end
end Harborth.BasePaper.Pencil.Strip
