import TwoEven47Shift
namespace Harborth.TwoEven47
open Even47 Even47.Cube Finset Module Polynomial Harborth.EvenStage.Positive.Filtration
noncomputable section
open scoped Classical
variable {k I J H : Type} [Field k] [Fintype I] [Fintype J] [Fintype H]
  {n t : ℕ}

def applyPoly (e : (I → k) →ₗ[k] (J → k)) : (I → k[X]) →ₗ[k] (J → k[X]) where
  toFun f j := ∑ i, (e (Pi.single i 1) j) • f i
  map_add' := by intros; funext j; simp [smul_add,sum_add_distrib]
  map_smul' := by
    intro c f
    funext j
    simp only [Pi.smul_apply,RingHom.id_apply,smul_sum]
    exact sum_congr rfl fun i _ => smul_comm _ _ _

omit [Fintype J] in
theorem apply_eval (e : (I → k) →ₗ[k] (J → k)) (f : I → k[X]) (z : k) :
    ev z (applyPoly e f) = e (ev z f) := by
  have h : ev z f = ∑ i, (f i).eval z • (Pi.single i 1 : I → k) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [h,map_sum]
  funext j
  simp only [applyPoly,LinearMap.coe_mk,AddHom.coe_mk,ev_apply,eval_finsetSum,eval_smul,
    map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun i _ => mul_comm _ _

omit [Fintype J] in
theorem apply_box (e : (I → k) →ₗ[k] (J → k)) {f : I → k[X]}
    (h : f ∈ Harborth.EvenStage.Positive.Filtration.box k I t) :
    applyPoly e f ∈ Harborth.EvenStage.Positive.Filtration.box k J t := by
  apply mem_box.mpr
  intro j
  rw [← mem_degreeLT]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem_degreeLT.mpr (mem_box.mp h i))

def atNodes (y : Fin n → k) (e : (I → k) →ₗ[k] (H → k)) :=
  LinearMap.pi fun c => e.comp (ev (y c))

theorem drop_ker {y : Fin n → k} (hy : Function.Injective y) (ht : t ≤ n)
    (U : Fin n → Submodule k (I → k)) (U' : Fin n → Submodule k (J → k))
    (s : (J → k) →ₗ[k] (I → k)) (e : (I → k) →ₗ[k] (H → k))
    (hs : Function.Injective s) (he : LinearMap.ker e = LinearMap.range s)
    (h : ∀ c v, s v ∈ U c → v ∈ U' c) :
    (finrank k (LinearMap.ker ((atNodes y e).domRestrict (space y U t))):ℤ) ≤ D y U' t := by
  obtain ⟨r,hr⟩ := s.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hs)
  let S := LinearMap.ker ((atNodes y e).domRestrict (space y U t))
  have back (f : S) (c : Fin n) : s (ev (y c) (applyPoly r f.val.val)) = ev (y c) f.val.val := by
    have g : ev (y c) f.val.val ∈ LinearMap.ker e := LinearMap.mem_ker.mpr
      (congrFun (LinearMap.mem_ker.mp f.property) c)
    rw [he] at g
    obtain ⟨v,hv⟩ := g
    rw [apply_eval,← hv,show r (s v) = v from LinearMap.congr_fun hr v]
  let φ : S →ₗ[k] space y U' t :=
    { toFun := fun f => ⟨applyPoly r f.val.val,mem_space.mpr
        ⟨apply_box _ (mem_space.mp f.val.property).1,fun c =>
          h c _ (by rw [back]; exact (mem_space.mp f.val.property).2 c)⟩⟩
      map_add' := by intros; apply Subtype.ext; exact map_add _ _ _
      map_smul' := by intros; apply Subtype.ext; exact map_smul _ _ _ }
  have inj : Function.Injective φ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    have z : applyPoly r f.val.val = 0 := congrArg Subtype.val hf
    apply Subtype.ext
    apply Subtype.ext
    refine box_zero_of_le hy (mem_space.mp f.val.property).1 (by simpa using ht) ?_
    intro i
    rw [← back f i,z,map_zero,map_zero]
  unfold D
  exact_mod_cast LinearMap.finrank_le_finrank_of_injective inj

#print axioms drop_ker
end
end Harborth.TwoEven47
namespace Harborth.TwoEven47
open Even47 Even47.Cube Module Harborth.EvenStage.Positive.Filtration
noncomputable section
variable {a d n t j : ℕ} (B : Table a d n) (y : Fin n → K a d)

def imageA (j t : ℕ) :=
  LinearMap.range ((atNodes y (traceMap a d j)).domRestrict (space y (localA B j) t))
def imageB (j t : ℕ) :=
  LinearMap.range ((atNodes y (traceMap a d j)).domRestrict (space y (localB B j) t))

theorem rest (hy : Function.Injective y) (ht : t ≤ n) (hj : j < min a d) :
    dimA B y j t + dimB B y j t ≤
      (finrank (K a d) ↥(imageA B y j t ⊔ imageB B y j t):ℤ) +
      finrank (K a d) ↥(imageA B y j t ⊓ imageB B y j t) +
      (dimA B y (j+1) t + dimB B y (j+1) t) := by
  have a₁ := drop_ker hy ht (localA B j) (localA B (j+1))
    (shift a d j) (traceMap a d j) shift_inj (division hj) (fun _ _ h => shift_localA h)
  have b₁ := drop_ker hy ht (localB B j) (localB B (j+1))
    (shift a d j) (traceMap a d j) shift_inj (division hj) (fun _ _ h => shift_localB h)
  have a₂ := ((atNodes y (traceMap a d j)).domRestrict (space y (localA B j) t)).finrank_range_add_finrank_ker
  have b₂ := ((atNodes y (traceMap a d j)).domRestrict (space y (localB B j) t)).finrank_range_add_finrank_ker
  have e := Submodule.finrank_sup_add_finrank_inf_eq (imageA B y j t) (imageB B y j t)
  unfold imageA imageB at e ⊢
  unfold dimA dimB
  unfold D at a₁ b₁ ⊢
  omega

#print axioms rest
end
end Harborth.TwoEven47
