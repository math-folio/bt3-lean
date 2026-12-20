module
public import LiftingProblem.BT3ExtensionRealize

/-! # A4. Finite orbits for fixed lower module -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C W : Set (Obj k A)} {X Y Z T U V : Obj k A}
namespace Extension

def NF (C W : Set (Obj k A)) : Prop :=
  ∀ X ∈ C, ∀ F : ℕ → Family W X, ∃ i j, i ≠ j ∧ Equivalent (F i) (F j)

variable {i : X.V →ₗ[A] Z.V} {j : Y.V →ₗ[A] V.V}

theorem restrict (hj : Injective j) (o : Orth C (V.quot (range j)))
    (a : X ∈ C) (g : Z.V →ₗ[A] V.V) :
    ∃ u : X.V →ₗ[A] Y.V, g.comp i = j.comp u := by
  have z := o X a ((range j).mkQ.comp (g.comp i))
  let l := (g.comp i).codRestrict (range j) (fun x ↦
    (Submodule.Quotient.mk_eq_zero _).mp (DFunLike.congr_fun z x))
  let e := LinearEquiv.ofInjective j hj
  exact ⟨e.symm.toLinearMap.comp l,LinearMap.ext fun x ↦
    congrArg Subtype.val (e.apply_symm_apply (l x)).symm⟩

theorem iso_equivalent (hi : Injective i) (hj : Injective j)
    (o : ∀ T ∈ W, Orth C T) (a : X ∈ C) (b : Y ∈ C)
    (m : Z.quot (range i) ∈ W) (n : V.quot (range j) ∈ W) (e : Z.V ≃ₗ[A] V.V) :
    Equivalent (image W i) (image W j) := by
  obtain ⟨u,hu⟩ := restrict (i := i) hj (o _ n) a e.toLinearMap
  obtain ⟨v,hv⟩ := restrict (i := j) hi (o _ m) b e.symm.toLinearMap
  let r : X.V ≃ₗ[A] Y.V := {
    u with
    invFun := v
    left_inv := fun x ↦ hi (by
      calc
        i (v (u x)) = e.symm (j (u x)) := (DFunLike.congr_fun hv _).symm
        _ = e.symm (e (i x)) := congrArg e.symm (DFunLike.congr_fun hu x).symm
        _ = i x := e.symm_apply_apply _)
    right_inv := fun y ↦ hj (by
      calc
        j (u (v y)) = e (i (v y)) := (DFunLike.congr_fun hu _).symm
        _ = e (e.symm (j y)) := congrArg e (DFunLike.congr_fun hv y).symm
        _ = j y := e.apply_symm_apply _) }
  exact ⟨r,preserves_of_map _ hu,preserves_of_map _ hv⟩

theorem finite_orbits [Module.Finite k A] (w : Wide W) (fin : ¬ InfiniteType W)
    (no : Discrete k A) (o : ∀ T ∈ W, Orth C T) : NF C W := by
  intro X a F
  obtain ⟨N,r⟩ := realize w fin X
  choose Z l b m d h using fun i ↦ r (F i)
  by_contra bad
  refine no N ⟨fun i ↦ (Z i).V,fun _ ↦ inferInstance,fun _ ↦ inferInstance,fun _ ↦ inferInstance,
    fun _ ↦ inferInstance,fun _ ↦ inferInstance,d,fun i j n eq ↦ ?_⟩
  obtain ⟨e,f,g⟩ := iso_equivalent (b i) (b j) o a a (m i) (m j) eq.some
  apply bad
  refine ⟨i,j,n,e,fun T t c hc ↦ ?_,fun T t c hc ↦ ?_⟩
  · rw [h j T t]
    rw [h i T t] at hc
    exact f _ t c hc
  · rw [h i T t]
    rw [h j T t] at hc
    exact g _ t c hc

end Extension
end LiftingProblem.BT3.FinitePart
