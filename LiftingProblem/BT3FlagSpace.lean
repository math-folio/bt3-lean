module
public import LiftingProblem.BT3ExtSpace

/-! # A1. Coordinates on the end-preserving changes of basis -/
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

theorem flag_of_ends (F : Module.End k Z) (p : Module.End A (Upper I Z))
    (q : Module.End A (lower I Z))
    (hp : ∀ z, project k I Z (F z) = p (project k I Z z))
    (hq : ∀ y : lower I Z, F y.val = (q y).val) : F ∈ flag k I Z := by
  refine ⟨fun a z ↦ ?_,fun a z hz ↦ ?_,fun a b z ↦ ?_⟩
  · change F (a • z) - a • F z ∈ lower I Z
    apply (project_zero (k := k)).mp
    rw [map_sub,hp,project_smul,map_smul,project_smul,hp,sub_self]
  · let y : lower I Z := ⟨_,hz⟩
    change F (a • y).val - a • F y.val = 0
    rw [hq,hq,map_smul,Submodule.coe_smul_of_tower,sub_self]
  · change F ((a*b) • z) - (a*b) • F z =
      a • (F (b • z) - b • F z) + (F (a • b • z) - a • F (b • z))
    rw [mul_smul,mul_smul,smul_sub]
    abel

theorem ends_of_flag (F : flag k I Z) : ∃ (p : Module.End A (Upper I Z))
    (q : Module.End A (lower I Z)), (∀ z, project k I Z (F.val z) = p (project k I Z z)) ∧
    ∀ y : lower I Z, F.val y.val = (q y).val := by
  have h : delta (act k A Z) (act k A Z) F.val ∈ shifts k I Z := F.property
  have keep (z : Z) (hz : z ∈ lower I Z) : F.val z ∈ lower I Z :=
    preserves (D := act k A Z) (F := F.val) (original_full I) h hz
  let q : Module.End A (lower I Z) := {
    toFun := fun y ↦ ⟨_,keep _ y.property⟩
    map_add' := fun _ _ ↦ Subtype.ext (map_add F.val _ _)
    map_smul' := fun a y ↦ by
      apply Subtype.ext
      change F.val (a • y.val) = a • F.val y.val
      exact sub_eq_zero.mp (h.2.1 a _ y.property) }
  let l : Z →ₗ[A] Upper I Z := {
    toFun := fun z ↦ project k I Z (F.val z)
    map_add' := fun _ _ ↦ by rw [map_add,map_add]
    map_smul' := fun a z ↦ by
      have e : project k I Z (F.val (a • z) - a • F.val z) = 0 := (project_zero (I := I) (k := k)).mpr (h.1 a z)
      rwa [map_sub,project_smul,sub_eq_zero] at e }
  have hl : lower I Z ≤ ker l := fun z hz ↦ by
    change project k I Z (F.val z) = 0
    exact project_zero.mpr (keep z hz)
  exact ⟨(lower I Z).liftQ l hl,
    q,fun _ ↦ rfl,fun _ ↦ rfl⟩

namespace Splitting
variable (t : Splitting k I Z)

abbrev Pieces (k : Type u) [Field k] [Algebra k A] (I : Ideal A) (Z : Type u)
    [AddCommGroup Z] [Module k Z] [Module A Z] [IsScalarTower k A Z] :=
  Module.End A (Upper I Z) × Module.End A (lower I Z) × (Upper I Z →ₗ[k] lower I Z)

def assemble (p : Pieces k I Z) : Module.End k Z :=
  t.s.comp ((p.1.restrictScalars k).comp (project k I Z)) +
    ((lower I Z).subtype.restrictScalars k).comp
      (((p.2.1.restrictScalars k).comp t.back) + p.2.2.comp (project k I Z))

theorem assembled (p : Pieces k I Z) (z : Z) :
    t.assemble p z = t.s (p.1 (project k I Z z)) +
      (p.2.1 (t.back z) + p.2.2 (project k I Z z)).val := rfl

theorem first (p : Pieces k I Z) (z : Z) :
    project k I Z (t.assemble p z) = p.1 (project k I Z z) := by
  rw [assembled,map_add,project_zero.mpr (Submodule.coe_mem _),add_zero]
  exact t.right _

theorem second (p : Pieces k I Z) (y : lower I Z) :
    t.assemble p y.val = (p.2.1 y).val := by
  rw [assembled,project_zero.mpr y.property,map_zero,map_zero,map_zero,zero_add,add_zero,back_lower]

def build : Pieces k I Z →ₗ[k] flag k I Z where
  toFun p := ⟨_,flag_of_ends _ p.1 p.2.1 (t.first p) (t.second p)⟩
  map_add' p q := by
    apply Subtype.ext
    ext z
    change t.assemble (p+q) z = t.assemble p z + t.assemble q z
    simp only [assembled,Prod.fst_add,Prod.snd_add,LinearMap.add_apply,map_add,Submodule.coe_add]
    abel
  map_smul' c p := by
    apply Subtype.ext
    ext z
    change t.assemble (c • p) z = c • t.assemble p z
    simp only [assembled,Prod.smul_fst,Prod.smul_snd,LinearMap.smul_apply,map_smul,
      Submodule.coe_add,Submodule.coe_smul_of_tower,smul_add]


theorem third (p : Pieces k I Z) (x : Upper I Z) :
    t.back (t.assemble p (t.s x)) = p.2.2 x := by
  rw [assembled,map_add,back_s,zero_add,back_lower,back_s,map_zero,zero_add]
  exact congrArg p.2.2 (t.right x)

theorem injective : Function.Injective t.build := by
  intro p q e
  have h (z : Z) : t.assemble p z = t.assemble q z := LinearMap.congr_fun (congrArg Subtype.val e) z
  refine Prod.ext (LinearMap.ext fun x ↦ ?_) (Prod.ext (LinearMap.ext fun y ↦ ?_)
    (LinearMap.ext fun x ↦ ?_))
  · obtain ⟨z,rfl⟩ := (lower I Z).mkQ_surjective x
    exact (t.first p z).symm.trans ((congrArg (project k I Z) (h z)).trans (t.first q z))
  · exact Subtype.ext ((t.second p y).symm.trans ((h y.val).trans (t.second q y)))
  · rw [← t.third p,← t.third q,h]

theorem surjective : Function.Surjective t.build := by
  intro F
  obtain ⟨p,q,hp,hq⟩ := ends_of_flag F
  let u := t.back.comp (F.val.comp t.s)
  refine ⟨(p,q,u),Subtype.ext (LinearMap.ext fun z ↦ ?_)⟩
  change t.assemble (p,q,u) z = F.val z
  rw [assembled,Submodule.coe_add,← hq]
  change t.s (p (project k I Z z)) +
    (F.val (t.back z).val + (t.back (F.val (t.s (project k I Z z)))).val) = _
  rw [back_val,back_val,map_sub,hp,show project k I Z (t.s _) = _ from t.right _]
  abel

theorem flag_dimension (k : Type u) [Field k] [Algebra k A] [Module k Z] [IsScalarTower k A Z]
    (I : Ideal A) [Module.Finite k Z] :
    finrank k (flag k I Z) = finrank k (Module.End A (Upper I Z)) +
      (finrank k (Module.End A (lower I Z)) + finrank k (Upper I Z) * finrank k (lower I Z)) := by
  obtain ⟨t⟩ := exists_splitting (Z := Z) k I
  have : Module.Finite k (lower I Z) :=
    inferInstanceAs (Module.Finite k ((lower I Z).restrictScalars k))
  have : Module.Finite k (Upper I Z) := Module.Finite.of_surjective
    (project k I Z) (lower I Z).mkQ_surjective
  have finite (V : Type u) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
      [Module.Finite k V] : Module.Finite k (Module.End A V) :=
    Module.Finite.of_injective (LinearMap.restrictScalarsₗ k A V V k)
      (LinearMap.restrictScalars_injective k)
  have := finite (Upper I Z)
  have := finite (lower I Z)
  rw [← (LinearEquiv.ofBijective t.build ⟨t.injective,t.surjective⟩).finrank_eq]
  unfold Pieces
  rw [finrank_prod,finrank_prod,finrank_linearMap k k]

end Splitting
end LiftingProblem.BT3.FinitePart
