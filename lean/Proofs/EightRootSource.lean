import EightTargetRank

/-! Common image comparisons, §9. -/
namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {u : Ix → K} {M N : Mask} {i k : Ix}
set_option maxHeartbeats 1400000

def rowList (u : Ix → K) (i : Ix) (c : K) (f : Ix → Bool) (j : Ix) :=
  c * (u i + u j) * (f j).toNat

lemma source_normal (hu : Function.Injective u) (g : Gauge M {i} ∅)
    (Q : Fin 2 → K) (k : Ix) :
    ∃ f : Ix → Bool, f k = false ∧ A u M Q = coord u (rowList u i (entry u Q i) f) ∧
      ∀ j, (∀ l, l ≠ i → l ≠ j → f l = false) → Gauge M ∅ {j} := by
  obtain ⟨a,b,e⟩ := g
  let r := residual M a b i
  let f (l : Ix) := r l ^^ r k
  refine ⟨f,by simp [f],?_,?_⟩
  · obtain ⟨x,y,w⟩ := source_raw hu e Q
    change coord u (raw u M Q) = _
    symm
    rw [← sub_eq_zero,← map_sub,coord_zero hu]
    refine ⟨x + entry u Q i * u i * (r k).toNat, y + entry u Q i * (r k).toNat,fun j => ?_⟩
    rw [Pi.sub_apply,rowList,show f j = (r j ^^ r k) from rfl,xor_nat,mul_add]
    have hj := w j (notMem_empty _)
    change entry u Q i * (u i + u j) * (r j).toNat = _ at hj
    rw [hj]; ring
  · intro j zero
    refine fix_row (O:={j}) (i:=i) (a:=a) (b:=b)
      (fun x y xy hx _ => e x y xy hx (notMem_empty _)) (r k) ?_
    intro l il lj
    have hz := zero l il.symm (by simpa using lj)
    change r l = r k
    unfold f at hz
    cases hx : r l <;> cases hy : r k <;> simp_all only [Bool.false_xor,Bool.true_xor,
      Bool.not_false,Bool.not_true,Bool.true_eq_false]

omit [CharP K 2] in
lemma row_coeff_ne {f : Ix → Bool} {c : K} (h : coord u (rowList u i c f) ≠ 0) : c ≠ 0 := by
  intro z
  have e : rowList u i c f = 0 := by funext j; simp [z,rowList]
  exact h (by rw [e,map_zero])

lemma source_point (hu : Function.Injective u) (g : Gauge M {i} ∅)
    (Q : Fin 2 → K) (ne : A u M Q ≠ 0)
    (h : ∃ c : K, A u M Q = c • point u k) : Gauge M ∅ {k} := by
  obtain ⟨a,b,e⟩ := g
  obtain ⟨x,y,r⟩ := source_raw hu e Q
  obtain ⟨c,hc⟩ := h
  change coord u (raw u M Q) = c • coord u (Pi.single k 1) at hc
  rw [← map_smul,← sub_eq_zero,← map_sub,coord_zero hu] at hc
  obtain ⟨s,t,w⟩ := hc
  have ev (l : Ix) (lk : l ≠ k) : raw u M Q l = s + u l*t := by
    simpa only [Pi.sub_apply,Pi.smul_apply,Pi.single_eq_of_ne lk,smul_zero,sub_zero] using w l
  have nz : entry u Q i ≠ 0 := by
    intro z
    apply ne
    apply (A_zero hu M Q).mpr
    refine ⟨x,y,fun l hl => ?_⟩
    apply CharTwo.add_eq_zero.mp
    rw [← r l hl,z,zero_mul,zero_mul]
  obtain ⟨z,hz⟩ := bit_affine hu (residual M a b i) {k} (by simp) (u i)
    (s+x) (t+y) (entry u Q i) (fun l lk => by
      rw [r l (notMem_empty _),ev l (by simpa using lk)]; ring)
  refine fix_row (O:={k}) (i:=i) (a:=a) (b:=b)
    (fun p q pq hp _ => e p q pq hp (notMem_empty _)) z ?_
  intro l il lk
  apply same_bit (K:=K)
  apply mul_left_cancel₀ (mul_ne_zero nz (mt CharTwo.add_eq_zero.mp (hu.ne il)))
  rw [r l (notMem_empty _),ev l (by simpa using lk),← hz]
  ring

omit [CharP K 2] in
lemma slope_unique {a b r t x y : K} (ab : a ≠ b) (nr : r ≠ 0)
    (p : r*(a+x) = t*(b+x)) (q : r*(a+y) = t*(b+y)) : x = y := by
  have e : r * (a-b) * (x-y) = 0 := by
    linear_combination (b+x) * q - (b+y) * p
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero nr (sub_ne_zero.mpr ab)))

lemma two_sources (hu : Function.Injective u) (g : Gauge M {i} ∅) (h : Gauge N {k} ∅)
    (ik : i ≠ k) (Q R : Fin 2 → K) (ne : A u M Q ≠ 0) (eq : A u M Q = A u N R) :
    ∃ j, Gauge M ∅ {j} ∧ Gauge N ∅ {j} := by
  obtain ⟨f,fk,p,gm⟩ := source_normal hu g Q k
  obtain ⟨s,si,q,gn⟩ := source_normal hu h R i
  let F := rowList u i (entry u Q i) f
  let G := rowList u k (entry u R k) s
  have nz : coord u F ≠ 0 := p ▸ ne
  have nz' : coord u G ≠ 0 := by rw [← show A u N R = coord u G from q,← eq]; exact ne
  have cf := row_coeff_ne nz
  have cg := row_coeff_ne nz'
  have pq : coord u F = coord u G := p.symm.trans (eq.trans q)
  rw [← sub_eq_zero,← map_sub,coord_zero hu] at pq
  obtain ⟨a,b,e⟩ := pq
  have hi := e i
  have hk := e k
  simp only [Pi.sub_apply,F,G,rowList,fk,si,CharTwo.add_self_eq_zero,
    Bool.toNat_false,Nat.cast_zero,mul_zero,zero_sub] at hi hk
  have same (l : Ix) : F l = G l := by
    apply sub_eq_zero.mp
    obtain ⟨a0,b0⟩ := affine_unique (a:=a) (b:=b) (c:=0) (d:=0) (hu.ne ik)
      (by simpa using hi.symm) (by simpa using hk.symm)
    simpa only [Pi.sub_apply,a0,b0,mul_zero,add_zero] using e l
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (show F ≠ 0 from fun z => nz (by rw [z,map_zero]))
  change F j ≠ 0 at hj
  have active (l : Ix) (hl : F l ≠ 0) :
      entry u Q i * (u i + u l) = entry u R k * (u k + u l) := by
    have fs : f l = true := by
      cases e : f l
      · exact False.elim (hl (by simp [F,rowList,e]))
      rfl
    have ss : s l = true := by
      cases e : s l
      · exact False.elim (hl (by rw [same]; simp [G,rowList,e]))
      rfl
    simpa only [F,G,rowList,fs,ss,Bool.toNat_true,Nat.cast_one,mul_one] using same l
  have vanish (l : Ix) (lj : l ≠ j) : F l = 0 := by
    by_contra ln
    exact lj (hu (slope_unique (hu.ne ik) cf (active l ln) (active j hj)))
  refine ⟨j,gm j ?_,gn j ?_⟩
  · intro l li lj
    have z := vanish l lj
    cases w : f l
    · rfl
    have nd := mt CharTwo.add_eq_zero.mp (hu.ne li.symm)
    simp [F,rowList,w,cf,nd] at z
  · intro l lk lj
    have z := (same l).symm.trans (vanish l lj)
    cases w : s l
    · rfl
    have nd := mt CharTwo.add_eq_zero.mp (hu.ne lk.symm)
    simp [G,rowList,w,cg,nd] at z

#print axioms two_sources
#print axioms source_point
end
end Harborth.EvenStage.Eight
