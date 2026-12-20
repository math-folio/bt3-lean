module

public import LiftingProblem.BT3Descent

/-! # G. Representation-infinite type survives every field extension -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Descent
open Module LinearMap TensorProduct
universe u
variable (k E A X : Type u) [Field k] [Field E] [Algebra k E] [Ring A] [Algebra k A]
  [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X]

def extend : E ⊗[k] A →ₐ[E] Module.End E (E ⊗[k] X) :=
  Algebra.TensorProduct.lift (Algebra.ofId E _)
    ((Module.End.baseChangeHom k E X).comp (Algebra.lsmul k k X (A := A)))
    (fun c _ ↦ Algebra.commutes c _)

local instance extModule : Module (E ⊗[k] A) (E ⊗[k] X) :=
  Module.compHom _ (extend k E A X).toRingHom

local instance extTower : IsScalarTower E (E ⊗[k] A) (E ⊗[k] X) :=
  IsScalarTower.of_algebraMap_smul fun r z ↦ LinearMap.congr_fun ((extend k E A X).commutes r) z

theorem extend_on (a : A) : extend k E A X (1 ⊗ₜ[k] a) =
    ((Algebra.lsmul k k X (A := A)) a).baseChange E :=
  (Algebra.TensorProduct.lift_tmul (Algebra.ofId E (Module.End E (E ⊗[k] X)))
    ((Module.End.baseChangeHom k E X).comp (Algebra.lsmul k k X (A := A)))
    (fun r _ ↦ Algebra.commutes r _) 1 a).trans
      ((congrArg (· * _) (map_one (Algebra.ofId E _))).trans (one_mul _))

local instance oldModule : Module A (E ⊗[k] X) :=
  Module.compHom _ ((extend k E A X).toRingHom.comp
    (Algebra.TensorProduct.includeRight (A := E)).toRingHom)

variable {k E A X} {Y : Type u} [AddCommGroup Y] [Module k Y] [Module A Y] [IsScalarTower k A Y]

theorem pure_action (a : A) (c : E) (x : X) :
    a • (c ⊗ₜ[k] x) = c ⊗ₜ[k] (a • x) :=
  have eq : extend k E A X (1 ⊗ₜ[k] a) =
      ((Algebra.lsmul k k X (A := A)) a).baseChange E := by
    exact extend_on k E A X a
  (LinearMap.congr_fun eq _).trans (baseChange_tmul _ _ _)

def pure (k A X : Type u) [Field k] [Algebra k E] [Ring A] [Algebra k A] [AddCommGroup X]
    [Module k X] [Module A X] [IsScalarTower k A X] (c : E) : X →ₗ[A] E ⊗[k] X where
  toFun x := c ⊗ₜ[k] x
  map_add' _ _ := tmul_add _ _ _
  map_smul' a x := (pure_action a c x).symm

def coeff (A X : Type u) [Ring A] [Algebra k A] [AddCommGroup X]
    [Module k X] [Module A X] [IsScalarTower k A X] (φ : Dual k E) : E ⊗[k] X →ₗ[A] X :=
  let u := TensorProduct.lift (φ.smulRight (LinearMap.id : X →ₗ[k] X))
  { toFun := u
    map_add' := map_add u
    map_smul' := fun a z ↦ TensorProduct.inductionOn (motive := fun z ↦ u (a • z) = a • u z) z
      (fun c x ↦ by
        rw [pure_action]
        exact smul_comm (φ c) a x)
      (fun x y hx hy ↦ by rw [smul_add,map_add,map_add,hx,hy,smul_add]) }

theorem coeff_pure (φ : Dual k E) (c : E) (x : X) :
    coeff A X φ (pure k A X c x) = φ c • x := TensorProduct.lift.tmul
      (f' := φ.smulRight (LinearMap.id : X →ₗ[k] X)) c x

def oldMap (f : E ⊗[k] X →ₗ[E ⊗[k] A] E ⊗[k] Y) : E ⊗[k] X →ₗ[A] E ⊗[k] Y where
  toFun := f
  map_add' := map_add f
  map_smul' a z := map_smul f (1 ⊗ₜ[k] a) z

theorem expand {ι : Type u} [DecidableEq ι] (A : Type u) [Ring A] [Algebra k A]
    [Module A X] [IsScalarTower k A X] (b : Basis ι k E) (z : E ⊗[k] X) :
    ∃ s : Finset ι, ∀ t, s ⊆ t →
      ∑ i ∈ t, pure k A X (b i) (coeff A X (b.coord i) z) = z := by
  refine TensorProduct.inductionOn z ?_ ?_
  · intro c x
    refine ⟨(b.repr c).support,fun t ht ↦ ?_⟩
    have he : ∑ i ∈ t, b.repr c i • b i = c :=
      (Finset.sum_subset ht (fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi,zero_smul])).symm.trans (b.linearCombination_repr c)
    exact (Finset.sum_congr rfl fun i _ ↦
      (congrArg (pure k A X (b i)) (coeff_pure (A := A) (b.coord i) c x)).trans
        (TensorProduct.tmul_smul (b.repr c i) (b i) x)).trans
      ((TensorProduct.sum_tmul t _ x).symm.trans (congrArg (· ⊗ₜ[k] x) he))
  · intro x y hx hy
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    exact ⟨s ∪ t,fun w hw ↦ by
      simp only [map_add,Finset.sum_add_distrib,hs w (Finset.subset_union_left.trans hw),
        ht w (Finset.subset_union_right.trans hw)]⟩

omit [Module k X] [IsScalarTower k A X] in
theorem through_other [IsArtinian A X] [IsNoetherian A X] (hx : Indecomposable A X)
    (hy : Indecomposable A Y) (ne : ¬ Nonempty (X ≃ₗ[A] Y))
    (f : X →ₗ[A] E ⊗[k] Y) (g : E ⊗[k] Y →ₗ[A] X) (x : X) :
    g (f x) ∈ radicalImage A X := by
  classical
  let b := Module.Free.chooseBasis k E
  obtain ⟨s,h⟩ := expand A b (f x)
  have hm := (radicalImage A X).sum_mem (t := s) (fun i _ ↦
    cross hx hy ne ((coeff A Y (b.coord i)).comp f) (g.comp (pure k A Y (b i))) x)
  exact ((map_sum g _ s).symm.trans (congrArg g (h s le_rfl))) ▸ hm

def Picks (A : Type u) [Ring A] [Algebra k A] [Module A X] [IsScalarTower k A X]
    (φ : Dual k E) (X' : Type u) [AddCommGroup X'] [Module (E ⊗[k] A) X'] : Prop :=
  ∃ (x : X) (p : E ⊗[k] X →ₗ[E ⊗[k] A] X') (i : X' →ₗ[E ⊗[k] A] E ⊗[k] X),
    p.comp i = LinearMap.id ∧ coeff A X φ (i (p (1 ⊗ₜ[k] x))) ∉ radicalImage A X

theorem pick [Module.Finite k X] {φ : Dual k E} (one : φ 1 = 1) (h : Indecomposable A X) :
    ∃ (U : Type u) (_ : AddCommGroup U) (_ : Module E U) (_ : Module (E ⊗[k] A) U)
      (_ : IsScalarTower E (E ⊗[k] A) U), Module.Finite E U ∧
      Indecomposable (E ⊗[k] A) U ∧ Picks (X := X) A φ U :=
  haveI := h.1
  haveI := Module.Finite.of_restrictScalars_finite k (Module.End A X) X
  let ⟨x,_,hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr
    (radicalImage_ne_top (A := A) (V := X)))
  have nz : coeff A X φ (1 ⊗ₜ[k] x) ∉ radicalImage A X :=
    have he : coeff A X φ (1 ⊗ₜ[k] x) = x :=
      (coeff_pure (A := A) φ 1 x).trans (by rw [one,one_smul])
    fun e ↦ hx (he ▸ e)
  let ⟨U,_,_,_,_,fin,ind,p,i,eq,hn⟩ := detect E (E ⊗[k] A) (1 ⊗ₜ[k] x)
    (coeff A X φ).toAddMonoidHom nz
  ⟨U,_,_,_,inferInstance,fin,ind,x,p,i,eq,hn⟩

theorem distinct [Module.Finite k X] {φ : Dual k E}
    {U V : Type u} [AddCommGroup U] [AddCommGroup V]
    [Module (E ⊗[k] A) U] [Module (E ⊗[k] A) V]
    (hx : Indecomposable A X) (hy : Indecomposable A Y)
    (ne : ¬ Nonempty (X ≃ₗ[A] Y)) (u : Picks (X := X) A φ U) (v : Picks (X := Y) A φ V) :
    ¬ Nonempty (U ≃ₗ[E ⊗[k] A] V) :=
  haveI : IsArtinian A X := isArtinian_of_tower k inferInstance
  haveI : IsNoetherian A X := isNoetherian_of_tower k inferInstance
  let ⟨x,p,i,_,out⟩ := u
  let ⟨_,q,j,eq,_⟩ := v
  fun ⟨e⟩ ↦
    let f := oldMap (j.comp (e.toLinearMap.comp p))
    let g := oldMap (i.comp (e.symm.toLinearMap.comp q))
    have mem := through_other hx hy ne (f.comp (pure k A X 1)) ((coeff A X φ).comp g) x
    have he : q (j (e (p (1 ⊗ₜ[k] x)))) = e (p (1 ⊗ₜ[k] x)) := LinearMap.congr_fun eq _
    out (by
      change coeff A X φ (i (e.symm (q (j (e (p (1 ⊗ₜ[k] x))))))) ∈ _ at mem
      rwa [he,e.symm_apply_apply] at mem)

/-- No restriction on the field extension, including its degree or separability. -/
theorem infinite (E : Type u) [Field E] [Algebra k E] (h : RepInfinite k A) :
    RepInfinite E (E ⊗[k] A) := by
  obtain ⟨X,_,_,_,_,finite,ind,ne⟩ := h
  have : ∀ j, Module.Finite k (X j) := finite
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : E) ≠ 0)
  choose U add modE modB tower fin irr hu using fun j ↦ pick hφ (ind j)
  exact ⟨U,add,modE,modB,tower,fin,irr,fun i j hij ↦
    distinct (ind i) (ind j) (ne i j hij) (hu i) (hu j)⟩

end LiftingProblem.BT3.Descent
