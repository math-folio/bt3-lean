module
public import LiftingProblem.BT3Minimal

/-! # A1. The characteristic submodule IZ and the induced action -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap
universe u
variable {k A B : Type u} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]

variable {I : Ideal A} {Z W : Type u} [AddCommGroup Z] [Module A Z]
  [AddCommGroup W] [Module A W]

abbrev lower (I : Ideal A) (Z : Type u) [AddCommGroup Z] [Module A Z] :=
  I • (⊤ : Submodule A Z)

theorem lower_mem {a : A} (ha : a ∈ I) (z : Z) : a • z ∈ lower I Z :=
  Submodule.smul_mem_smul ha Submodule.mem_top

theorem Last.kills (h : Last I) {a : A} (ha : a ∈ Ring.jacobson A) {z : Z}
    (hz : z ∈ lower I Z) : a • z = 0 :=
  have e : Ring.jacobson A • lower I Z = ⊥ := by
    rw [lower,← Submodule.mul_smul,h.2.2.1,Submodule.bot_smul]
  show a • z ∈ (⊥ : Submodule A Z) from e ▸ (show a • z ∈ Ring.jacobson A • lower I Z from
    Submodule.smul_mem_smul ha hz)

theorem lower_map (I : Ideal A) (f : Z →ₗ[A] W) : Submodule.map f (lower I Z) ≤ lower I W := by
  rw [lower,Submodule.map_smul'']
  exact smul_mono_right _ le_top

theorem lower_equiv (I : Ideal A) (f : Z ≃ₗ[A] W) :
    Submodule.map f.toLinearMap (lower I Z) = lower I W := by
  rw [lower,Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr f.surjective]

theorem killed_quotient (I : Ideal A) {a : A} (ha : a ∈ I) (x : Z ⧸ lower I Z) :
    a • x = 0 := by
  obtain ⟨z,rfl⟩ := (lower I Z).mkQ_surjective x
  rw [← map_smul,Submodule.mkQ_apply]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (lower_mem ha z)

variable [Module k Z] [IsScalarTower k A Z]

theorem semisimple_killed [IsArtinianRing A] (h : ∀ a ∈ Ring.jacobson A, ∀ z : Z, a • z = 0)
    (k : Type u) [Field k] [Algebra k A] [Module k Z] [IsScalarTower k A Z] :
    IsSemisimpleModule A Z := by
  let J := Ring.jacobson A
  let f := Ideal.Quotient.liftₐ J (Algebra.lsmul k k Z (A := A))
    (fun a ha ↦ LinearMap.ext (h a ha))
  let : Module (A ⧸ J) Z := Module.compHom _ f.toRingHom
  let e : Z →ₛₗ[Ideal.Quotient.mk J] Z :=
    { toFun := _root_.id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact (e.isSemisimpleModule_iff_of_bijective Function.bijective_id).mpr inferInstance


theorem Last.semisimple (k : Type u) [Field k] [Algebra k A] [Module k Z] [IsScalarTower k A Z]
    [IsArtinianRing A] (h : Last I) : IsSemisimpleModule A (lower I Z) :=
  semisimple_killed (fun _ ha z ↦ Subtype.ext (h.kills ha z.property)) k

abbrev Upper (I : Ideal A) (Z : Type u) [AddCommGroup Z] [Module A Z] := Z ⧸ lower I Z

structure Splitting (k : Type u) [Field k] [Algebra k A] (I : Ideal A) (Z : Type u)
    [AddCommGroup Z] [Module A Z] [Module k Z] [IsScalarTower k A Z] where
  s : Upper I Z →ₗ[k] Z
  right : ∀ x, (lower I Z).mkQ (s x) = x

theorem exists_splitting (k : Type u) [Field k] [Algebra k A] [Module k Z] [IsScalarTower k A Z]
    (I : Ideal A) : Nonempty (Splitting k I Z) :=
  let p := (lower I Z).mkQ
  let ⟨s,h⟩ := exists_rightInverse_of_surjective (p.restrictScalars k)
    (range_eq_top.mpr (lower I Z).mkQ_surjective)
  ⟨⟨s,fun x ↦ LinearMap.congr_fun h x⟩⟩

namespace Splitting
variable (t : Splitting k I Z)

def error (a : A) (x : Upper I Z) : lower I Z :=
  ⟨a • t.s x - t.s (a • x),by
    apply (lower I Z).ker_mkQ.le; rw [mem_ker,map_sub,map_smul,t.right,t.right,sub_self]⟩

def cocycle : A →ₗ[k] Upper I Z →ₗ[k] lower I Z :=
  LinearMap.mk₂ k t.error
    (fun a b x ↦ Subtype.ext (by
      simp only [error,Submodule.coe_add,add_smul,map_add]
      abel))
    (fun c a x ↦ Subtype.ext (by
      simp only [error,Submodule.coe_smul_of_tower,smul_assoc,map_smul,smul_sub]))
    (fun a x y ↦ Subtype.ext (by
      simp only [error,Submodule.coe_add,map_add,smul_add]
      abel))
    (fun c a x ↦ Subtype.ext (by
      simp only [error,Submodule.coe_smul_of_tower,map_smul,smul_comm a c,smul_sub]))

theorem formula (a : A) (x : Upper I Z) :
    (t.cocycle a x : Z) = a • t.s x - t.s (a • x) := rfl

theorem leibniz (a b : A) (x : Upper I Z) :
    t.cocycle (a*b) x = a • t.cocycle b x + t.cocycle a (b • x) := by
  apply Subtype.ext
  simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,formula,mul_smul,smul_sub]
  abel

theorem intrinsic (h : Last I) {a : A} (ha : a ∈ I) (z : Z) :
    (t.cocycle a ((lower I Z).mkQ z) : Z) = a • z := by
  rw [formula,killed_quotient I ha,map_zero,sub_zero]
  apply sub_eq_zero.mp
  rw [← smul_sub]
  apply h.kills (h.2.1 ha)
  apply (lower I Z).ker_mkQ.le; rw [mem_ker,map_sub,t.right,sub_self]


theorem generates (h : Last I) :
    Submodule.span k (Set.range (fun p : I × Upper I Z ↦ t.cocycle p.1.val p.2)) = ⊤ := by
  let U := Submodule.span k (Set.range (fun p : I × Upper I Z ↦ t.cocycle p.1.val p.2))
  refine eq_top_iff.mpr fun y _ ↦ ?_
  obtain ⟨hy,e⟩ := Submodule.smul_induction_on
    (p := fun z ↦ ∃ hz : z ∈ lower I Z, (⟨z,hz⟩ : lower I Z) ∈ U)
    y.property (fun a ha z _ ↦ ⟨lower_mem ha z,Submodule.subset_span
      ⟨(⟨a,ha⟩,(lower I Z).mkQ z),Subtype.ext (t.intrinsic h ha z)⟩⟩)
    (fun _ _ ⟨hx,ex⟩ ⟨hy,ey⟩ ↦ ⟨(lower I Z).add_mem hx hy,U.add_mem ex ey⟩)
  exact e

end Splitting
end LiftingProblem.BT3.FinitePart
