import NineCollisionRatio
namespace Harborth.EvenStage.Nine
variable {K : Type} [Field K] [CharP K 2] {ι : Type}
    {M : ι → Mask} {O : Finset Ix}

omit [Field K] [CharP K 2] in
private lemma sep_nodes {n : ℕ} (L R : Fin n → Ix) (hl : Function.Injective L)
    (sep : ∀ i j, L i ≠ R j) (x : Ix → K)
    (shape : ∀ e i, x i = x (L e) ↔ i = L e ∨ i = R e) :
    Function.Injective (fun i => x (L i)) := by
  intro i j h
  exact ((shape j (L i)).mp h).resolve_right (sep i j) |> hl

private def Tests {n : ℕ} (M : ι → Mask) (O : Finset Ix) (L R : Fin n → Ix)
    (x : Ix → K) (c : Fin n → K) :=
  ∀ k (r : Fin 2), ∃ α β : K, ∀ j, j ∉ O →
    ∑ e, c e * x (L e)^r.val * (x (L e) + x j) * (M k (L e) j ^^ M k (R e) j).toNat = α + x j * β

omit [CharP K 2] in
private lemma combine {n : ℕ} {L R : Fin n → Ix} {x : Ix → K} {c : Fin n → K}
    (aff : Tests M O L R x c) (t : K) (k : ι) :
    ∃ α β : K, ∀ j, j ∉ O →
      ∑ e, c e * (x (L e) - t) * (x (L e) + x j) * (M k (L e) j ^^ M k (R e) j).toNat =
        α + x j * β := by
  obtain ⟨a,b,f⟩ := aff k 0
  obtain ⟨u,v,g⟩ := aff k 1
  refine ⟨u-t*a,v-t*b,fun j hj => ?_⟩
  calc
    _ = (∑ e, c e * x (L e)^(1 : Fin 2).val * (x (L e) + x j) * (M k (L e) j ^^ M k (R e) j).toNat) -
        t * ∑ e, c e * x (L e)^(0 : Fin 2).val * (x (L e) + x j) * (M k (L e) j ^^ M k (R e) j).toNat := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.val_zero,Fin.val_one,pow_one,pow_zero]
      ring
    _ = _ := by rw [f j hj,g j hj]; ring

omit [CharP K 2] in
private lemma three_sum (i j l : Fin 3) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (F : Fin 3 → K) : (∑ e, F e) = F i + F j + F l := by
  have eq : Finset.univ = ({i,j,l} : Finset (Fin 3)) := by
    ext e
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    omega
  rw [eq,Finset.sum_insert (by simp [ij,il]),Finset.sum_insert (by simp [jl]),Finset.sum_singleton,add_assoc]

private theorem compare_pair (ho : O.card ≤ 1) (L R : Fin 3 → Ix)
    (hl : Function.Injective L) (sep : ∀ i j, L i ≠ R j) (edge : ∀ i, Edge M O (L i) (R i))
    (x : Ix → K) (shape : ∀ e i, x i = x (L e) ↔ i = L e ∨ i = R e)
    (rest : ∀ i j, (∀ e, x i ≠ x (L e)) → x i = x j → i = j)
    (c : Fin 3 → K) (aff : Tests M O L R x c)
    (i j l : Fin 3) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (ci : c i ≠ 0) :
    Comparison M O (L i) (R i) (L j) (R j) (L l) (R l) := by
  have inj := sep_nodes L R hl sep x shape
  let r := c i * (x (L i) - x (L l))
  let s := c j * (x (L j) - x (L l))
  have nr : r ≠ 0 := mul_ne_zero ci (sub_ne_zero.mpr (inj.ne il))
  obtain ⟨_,_,D,t,u,v,w⟩ := collision_ratio (edge i) (edge j) ho x _ _ (inj.ne ij)
    (shape i) (shape j) r s (.inl nr) (by
      intro k
      obtain ⟨α,β,h⟩ := combine aff (x (L l)) k
      refine ⟨α,β,fun p hp => ?_⟩
      have eq := h p hp
      rw [three_sum i j l ij il jl] at eq
      simpa only [sub_self,mul_zero,zero_mul,add_zero] using eq)
  refine ⟨D,u,v,?_⟩
  by_cases eq : x t = x (L l)
  · exact .inr fun y hy => by
      simpa only [Finset.mem_insert,Finset.mem_singleton] using
        (shape l y).mp ((w y hy).2.2.trans eq)
  · left
    apply Finset.card_le_one.mpr
    intro y hy z hz
    refine rest y z ?_ ((w y hy).2.2.trans (w z hz).2.2.symm)
    intro e
    rcases show e = i ∨ e = j ∨ e = l by omega with rfl|rfl|rfl
    · exact (w y hy).1
    · exact (w y hy).2.1
    · exact fun g => eq ((w y hy).2.2.symm.trans g)

theorem singleton (ho : O.card ≤ 1) (L R : Fin 3 → Ix)
    (hl : Function.Injective L) (_hr : Function.Injective R) (sep : ∀ i j, L i ≠ R j)
    (edge : ∀ i, Edge M O (L i) (R i)) (x : Ix → K)
    (shape : ∀ e i, x i = x (L e) ↔ i = L e ∨ i = R e)
    (rest : ∀ i j, (∀ e, x i ≠ x (L e)) → x i = x j → i = j)
    (c : Fin 3 → K) (ne : c ≠ 0)
    (aff : ∀ k (r : Fin 2), ∃ α β : K, ∀ j, j ∉ O →
      ∑ e, c e * x (L e)^r.val * (x (L e) + x j) * (M k (L e) j ^^ M k (R e) j).toNat =
        α + x j * β) : ∃ j, ∀ i, ¬ Edge M (insert j O) (L i) (R i) := by
  obtain ⟨i,ci⟩ := Function.ne_iff.mp ne
  obtain ⟨j,l,ij,il,jl⟩ : ∃ j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l := by
    fin_cases i
    · exact ⟨1,2,by decide⟩
    · exact ⟨0,2,by decide⟩
    · exact ⟨0,1,by decide⟩
  have p := compare_pair ho L R hl sep edge x shape rest c aff i j l ij il jl ci
  have q := compare_pair ho L R hl sep edge x shape rest c aff i l j il ij jl.symm ci
  obtain ⟨t,hi,hj,hl⟩ := common ho p q
  refine ⟨t,fun e => ?_⟩
  rcases show e = i ∨ e = j ∨ e = l by omega with rfl|rfl|rfl
  · exact hi
  · exact hj
  · exact hl

theorem two_false (ho : O.card ≤ 1) (L R : Fin 2 → Ix)
    (hl : Function.Injective L) (_hr : Function.Injective R) (sep : ∀ i j, L i ≠ R j)
    (edge : ∀ i, Edge M O (L i) (R i)) (x : Ix → K)
    (shape : ∀ e i, x i = x (L e) ↔ i = L e ∨ i = R e)
    (_rest : ∀ i j, (∀ e, x i ≠ x (L e)) → x i = x j → i = j)
    (c : Fin 2 → K) (ne : c ≠ 0)
    (aff : ∀ k (r : Fin 2), ∃ α β : K, ∀ j, j ∉ O →
      ∑ e, c e * x (L e)^r.val * (x (L e) + x j) * (M k (L e) j ^^ M k (R e) j).toNat =
        α + x j * β) : False := by
  obtain ⟨i,ci⟩ := Function.ne_iff.mp ne
  obtain ⟨j,ij⟩ : ∃ j : Fin 2, i ≠ j := by
    fin_cases i
    · exact ⟨1,by decide⟩
    · exact ⟨0,by decide⟩
  have inj := sep_nodes L R hl sep x shape
  let r := c i * (x (L i) - x (L j))
  have nr : r ≠ 0 := mul_ne_zero ci (sub_ne_zero.mpr (inj.ne ij))
  apply (collision_ratio (edge i) (edge j) ho x _ _ (inj.ne ij)
    (shape i) (shape j) r 0 (.inl nr) ?_).2.1 rfl
  intro k
  obtain ⟨α,β,h⟩ := combine (M:=M) (O:=O) (L:=L) (R:=R) (x:=x) (c:=c) aff (x (L j)) k
  refine ⟨α,β,fun p hp => ?_⟩
  have eq := h p hp
  have univ : Finset.univ = ({i,j} : Finset (Fin 2)) := by
    ext e
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    omega
  rw [univ,Finset.sum_insert (by simp [ij]),Finset.sum_singleton] at eq
  simpa only [sub_self,mul_zero,zero_mul,add_zero] using eq

#print axioms singleton
#print axioms two_false
end Harborth.EvenStage.Nine
