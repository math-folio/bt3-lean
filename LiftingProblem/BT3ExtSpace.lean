module
public import LiftingProblem.BT3OrbitBound

/-! # A1. Coordinates on the space of extensions with given ends -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap
universe u
variable {k A B : Type u} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
open Filter

variable {Z : Type u} [AddCommGroup Z] [Module k Z]
open TensorProduct
variable [Module A Z] [IsScalarTower k A Z] {I : Ideal A}

variable {X Y : Type u} [AddCommGroup X] [AddCommGroup Y] [Module k X] [Module k Y]
  [Module A X] [Module A Y] [IsScalarTower k A X] [IsScalarTower k A Y]

def cycles (k A X Y : Type u) [Field k] [Ring A] [Algebra k A] [AddCommGroup X]
    [AddCommGroup Y] [Module k X] [Module k Y] [Module A X] [Module A Y]
    [IsScalarTower k A X] [IsScalarTower k A Y] : Submodule k (A →ₗ[k] X →ₗ[k] Y) where
  carrier := {f | ∀ a b x, f (a*b) x = a • f b x + f a (b • x)}
  zero_mem' := fun _ _ _ ↦ by simp only [LinearMap.zero_apply,smul_zero,add_zero]
  add_mem' := fun {f g} hf hg a b x ↦ by
    simp only [LinearMap.add_apply,hf a b x,hg a b x,smul_add]
    abel
  smul_mem' := fun c f hf a b x ↦ by
    simp only [LinearMap.smul_apply,hf a b x,smul_comm a c,smul_add]

def project (k : Type u) [Field k] [Algebra k A] (I : Ideal A) (Z : Type u)
    [AddCommGroup Z] [Module k Z] [Module A Z] [IsScalarTower k A Z] :
    Z →ₗ[k] Upper I Z := (lower I Z).mkQ.restrictScalars k

theorem project_zero {z : Z} : project k I Z z = 0 ↔ z ∈ lower I Z :=
  Submodule.Quotient.mk_eq_zero _

theorem project_smul (a : A) (z : Z) :
    project k I Z (a • z) = a • project k I Z z :=
  map_smul (lower I Z).mkQ a z

def realize (I : Ideal A) :
    cycles k A (Upper I Z) (lower I Z) →ₗ[k] shifts k I Z := by
  let lift := fun (f : cycles k A (Upper I Z) (lower I Z)) ↦
    LinearMap.mk₂ k (fun a z ↦ (f.val a (project k I Z z)).val)
      (fun _ _ _ ↦ by rw [map_add]; rfl)
      (fun _ _ _ ↦ by rw [map_smul]; rfl)
      (fun _ _ _ ↦ by rw [map_add,map_add]; rfl)
      (fun _ _ _ ↦ by rw [map_smul,map_smul]; rfl)
  have mem (f) : lift f ∈ shifts k I Z :=
    ⟨fun a z ↦ (f.val a (project k I Z z)).property,
      fun a z hz ↦ by
        change (f.val a (project k I Z z)).val = 0
        rw [project_zero.mpr hz,map_zero]
        rfl,
      fun a b z ↦ by
        change (f.val (a*b) (project k I Z z)).val =
          a • (f.val b (project k I Z z)).val + (f.val a (project k I Z (b • z))).val
        rw [project_smul,f.property a b]
        rfl⟩
  exact { toFun := fun f ↦ ⟨lift f,mem f⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }

theorem realize_apply (f : cycles k A (Upper I Z) (lower I Z)) (a : A) (z : Z) :
    (realize I f).val a z = (f.val a (project k I Z z)).val := rfl

namespace Splitting
variable (t : Splitting k I Z)
theorem residual (z : Z) : z - t.s (project k I Z z) ∈ lower I Z := by
  apply (project_zero (k := k)).mp
  rw [map_sub,show project k I Z (t.s _) = _ from t.right _,sub_self]

def back : Z →ₗ[k] lower I Z :=
  LinearMap.codRestrict ((lower I Z).restrictScalars k)
    (LinearMap.id - t.s.comp (project k I Z)) t.residual

theorem back_val (z : Z) : (t.back z).val = z - t.s (project k I Z z) := rfl

theorem back_lower (y : lower I Z) : t.back y.val = y := by
  apply Subtype.ext
  rw [back_val,project_zero.mpr y.property,map_zero,sub_zero]

theorem back_s (x : Upper I Z) : t.back (t.s x) = 0 := by
  apply Subtype.ext
  rw [back_val,show project k I Z (t.s x) = x from t.right x,sub_self]
  rfl


theorem shifts_dimension (k : Type u) [Field k] [Algebra k A] [Module k Z] [IsScalarTower k A Z]
    (I : Ideal A) :
    finrank k (shifts k I Z) = finrank k (cycles k A (Upper I Z) (lower I Z)) := by
  obtain ⟨t⟩ := exists_splitting (Z := Z) k I
  refine (LinearEquiv.finrank_eq (LinearEquiv.ofBijective (realize (k := k) (Z := Z) I) ⟨?_,?_⟩)).symm
  · intro f g e
    apply Subtype.ext
    ext a x
    have eq := LinearMap.congr_fun (LinearMap.congr_fun (congrArg Subtype.val e) a) (t.s x)
    rw [realize_apply,realize_apply,show project k I Z (t.s x) = x from t.right x] at eq
    exact eq
  · intro F
    let f := LinearMap.mk₂ k (fun a x ↦ t.back (F.val a (t.s x)))
      (fun _ _ _ ↦ by rw [map_add,LinearMap.add_apply,map_add])
      (fun _ _ _ ↦ by rw [map_smul,LinearMap.smul_apply,map_smul])
      (fun _ _ _ ↦ by rw [map_add,map_add,map_add])
      (fun _ _ _ ↦ by rw [map_smul,map_smul,map_smul])
    have e (a : A) (x : Upper I Z) : (f a x).val = F.val a (t.s x) :=
      congrArg Subtype.val (t.back_lower ⟨_,F.property.1 a (t.s x)⟩)
    have mem : f ∈ cycles k A (Upper I Z) (lower I Z) := by
      intro a b x
      apply Subtype.ext
      have z := F.property.2.1 a _ (t.error b x).property
      change F.val a (b • t.s x - t.s (b • x)) = 0 at z
      rw [map_sub,sub_eq_zero] at z
      rw [Submodule.coe_add,Submodule.coe_smul_of_tower,e,e,e,F.property.2.2,z]
    refine ⟨⟨f,mem⟩,Subtype.ext (LinearMap.ext fun a ↦ LinearMap.ext fun z ↦ ?_)⟩
    rw [realize_apply]
    have m := F.property.2.1 a _ (t.residual z)
    rw [map_sub,sub_eq_zero] at m
    exact (e a _).trans m.symm

end Splitting
end LiftingProblem.BT3.FinitePart
