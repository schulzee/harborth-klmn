import TwoOdd47Pairs
import ThreeOdd47Final
namespace Harborth.TwoOdd47
open Harborth.ThreeOdd47 Harborth.ThreeOdd47.Mixed
open Harborth.TwoEven47.TraceSystem
open Harborth.TwoEven47 (atNodes drop_ker graphs dualGraphs)
open Finset Module Harborth.EvenStage.Positive.Filtration
noncomputable section
variable {a d n t j : ℕ} (B : B1 a d n) (b : Fin n) (w : Fin n → K a d)

def frontA (j t : ℕ) := (atNodes w (traceA (K a d) a d j)).domRestrict
  (space w (localA (RingHom.id _) B j) t)
def frontB (j t : ℕ) := (atNodes w (traceB (K a d) a d j)).domRestrict
  (space w (localB (RingHom.id _) B j) t)

def imA (j t : ℕ) := LinearMap.range (frontA B w j t)
def imB (j t : ℕ) := LinearMap.range (frontB B w j t)

theorem sup_Q (hj : j ≤ min a d) (ha : 0 < a) (hd : 0 < d) (hk : 3 ≤ a+d+1) (hy : Function.Injective w) (ht : t ≤ n) :
    imA B w j t ⊔ imB B w j t ≤ (Qtarget B b w t).map (read w j) := by
  apply sup_le
  · rintro _ ⟨f,rfl⟩
    exact ⟨_,qA B b w hj ha hd hk hy ht f.property,read_lift (l:=a+1) (m:=d) (j:=j) w (by omega) true (mem_space.mp f.property).1 _⟩
  · rintro _ ⟨f,rfl⟩
    exact ⟨_,qB B b w hj ha hd hk hy ht f.property,read_lift (l:=a) (m:=d+1) (j:=j) w (by omega) false (mem_space.mp f.property).1 _⟩

theorem inf_P (hj : j ≤ min a d) (ha : 0 < a) (hd : 0 < d) (hk : 3 ≤ a+d+1) (hy : Function.Injective w) (ht : t ≤ n) :
    imA B w j t ⊓ imB B w j t ≤ (Ptarget B b w t).map (read w j) := by
  rintro _ ⟨⟨f,rfl⟩,⟨g,he⟩⟩
  have fa := qA B b w hj ha hd hk hy ht f.property
  have gb := qB B b w hj ha hd hk hy ht g.property
  have eq : LA B b w t f.val = LB B b w t g.val := by
    apply sub_eq_zero.mp
    apply zero_front B b hk ((Qtarget B b w t).sub_mem fa gb)
    intro i
    rw [Pi.sub_apply,sub_eq_zero]
    exact equal_front hj hy ht (mem_space.mp f.property).1 (mem_space.mp g.property).1 he.symm i
  refine ⟨LA B b w t f.val,?_,read_lift (l:=a+1) (m:=d) (j:=j) w (by omega) true (mem_space.mp f.property).1 _⟩
  refine mem_space.mpr ⟨(mem_space.mp fa).1,fun r => ?_⟩
  cases hr : ix a d r with
  | inl p => exact pA B b w hj ha hd hk hy ht f.property r p hr
  | inr q =>
    rw [eq]
    exact pB B b w hj ha hd hk hy ht g.property r q hr


abbrev total (j t : ℕ) :=
  D w (localA (RingHom.id _) B j) t + D w (localB (RingHom.id _) B j) t

theorem count_pairs (j t : ℕ) :
    total B w j t = finrank (K a d) ↥(imA B w j t ⊔ imB B w j t) + D w (pairs B j) t := by
  let k := (frontA B w j t).coprod (frontB B w j t)
  let u : LinearMap.ker k →ₗ[K a d] space w (pairs B j) t :=
    { toFun := fun f => ⟨Sum.elim f.val.1.val f.val.2.val,by
        obtain ⟨fa,ha⟩ := mem_space.mp f.val.1.property
        obtain ⟨fb,hb⟩ := mem_space.mp f.val.2.property
        refine mem_space.mpr ⟨mem_box.mpr ?_,fun c => ⟨ha c,hb c,?_⟩⟩
        · rintro (i|i)
          · exact mem_box.mp fa i
          exact mem_box.mp fb i
        have e := LinearMap.mem_ker.mp f.property
        unfold k at e
        rw [LinearMap.coprod_apply] at e
        funext r
        exact CharTwo.add_eq_zero.mp (congrFun (congrFun e c) r)⟩
      map_add' := by intros;apply Subtype.ext;funext i;cases i <;> rfl
      map_smul' := by intros;apply Subtype.ext;funext i;cases i <;> rfl }
  have inj : Function.Injective u := by
    intro f g e
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (funext fun i => congrFun (congrArg Subtype.val e) (.inl i)))
      (Subtype.ext (funext fun i => congrFun (congrArg Subtype.val e) (.inr i)))
  have surj : Function.Surjective u := by
    intro f
    obtain ⟨hf,he⟩ := mem_space.mp f.property
    refine ⟨⟨(⟨f.val ∘ Sum.inl,mem_space.mpr ⟨mem_box.mpr (fun i => mem_box.mp hf (.inl i)),
      fun c => (he c).1⟩⟩,⟨f.val ∘ Sum.inr,mem_space.mpr ⟨mem_box.mpr (fun i => mem_box.mp hf (.inr i)),
      fun c => (he c).2.1⟩⟩),LinearMap.mem_ker.mpr ?_⟩,?_⟩
    · unfold k
      rw [LinearMap.coprod_apply]
      funext c r
      exact CharTwo.add_eq_zero.mpr (congrFun (he c).2.2 r)
    apply Subtype.ext;funext i;cases i <;> rfl
  have h := k.finrank_range_add_finrank_ker
  rw [(LinearEquiv.ofBijective u ⟨inj,surj⟩).finrank_eq,finrank_prod] at h
  unfold k at h
  rw [LinearMap.range_coprod] at h
  unfold total imA imB D
  exact_mod_cast h.symm

#print axioms count_pairs
#print axioms sup_Q
#print axioms inf_P
end
end Harborth.TwoOdd47
