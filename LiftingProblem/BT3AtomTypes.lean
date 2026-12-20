module
public import LiftingProblem.BT3Atoms

/-! # A1. Finiteness of the types needed for the multiplicity calculation -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

variable {I : Ideal A} {P Q : Ends k A}

namespace Ends

variable [I.IsTwoSided]

theorem source_repeat (nf : ¬ RepInfinite k (A ⧸ I)) (R : ℕ → Ends k A)
    (h : ∀ i, Atom I (R i)) :
    ∃ e : ℕ ↪ ℕ, ∀ i j, Nonempty ((R (e i)).X.V ≃ₗ[A] (R (e j)).X.V) := by
  let X := fun i ↦ (R i).X.V
  apply (homogeneous A X).resolve_right
  rintro ⟨e,he⟩
  let f := fun i ↦ Ideal.Quotient.liftₐ I (Algebra.lsmul k k (X (e i)) (A := A))
    (fun a ha ↦ LinearMap.ext ((h (e i)).1.1 a ha))
  let Y := fun i ↦ X (e i)
  let m : ∀ i, Module (A ⧸ I) (Y i) := fun i ↦ Module.compHom _ (f i).toRingHom
  have tower : ∀ i, IsScalarTower k (A ⧸ I) (Y i) := fun i ↦
    IsScalarTower.of_algebraMap_smul fun r y ↦ by
      change f i (algebraMap k _ r) y = _
      rw [AlgHom.commutes]
      rfl
  have compat : ∀ i, IsScalarTower A (A ⧸ I) (Y i) :=
    fun i ↦ ⟨fun a b y ↦ by
      change f i (Ideal.Quotient.mk I a * b) y = _
      rw [map_mul]
      rfl⟩
  refine nf ⟨Y,fun _ ↦ inferInstance,fun _ ↦ inferInstance,m,tower,fun _ ↦ inferInstance,
    fun i ↦ ⟨(h (e i)).2.1,fun W T c ↦ ?_⟩,fun i j n ⟨l⟩ ↦ ?_⟩
  · have cc := (Submodule.isCompl_restrictScalars_iff A).mpr c
    exact ((h (e i)).2.2 _ _ cc).imp
      (Submodule.restrictScalars_eq_bot_iff A _ _).mp (Submodule.restrictScalars_eq_bot_iff A _ _).mp
  · exact he i j n ⟨l.restrictScalars A⟩

def atomSetoid (I : Ideal A) : Setoid {P : Ends k A // Atom I P} :=
  ⟨fun P Q ↦ Iso P.val Q.val,fun P ↦ Iso.refl P.val,fun h ↦ Iso.symm h,fun h g ↦ Iso.trans h g⟩

abbrev Types (k : Type u) [Field k] [Algebra k A] (I : Ideal A) :=
  Quotient (atomSetoid (k := k) I)

theorem finite_atoms [Module.Finite k A] (nf : ¬ RepInfinite k (A ⧸ I)) (no : Discrete k A) :
    Finite (Types k I) := by
  by_contra bad
  have : Infinite (Types k I) := ⟨bad⟩
  let g := Infinite.natEmbedding (Types k I)
  let R := fun i ↦ (g i).out.val
  have ha (i) : Atom I (R i) := (g i).out.property
  obtain ⟨e,he⟩ := source_repeat nf R ha
  let Y := fun i ↦ (R (e i)).Y.V
  apply no (finrank k I * (R (e 0)).X.dim)
  refine ⟨Y,fun _ ↦ inferInstance,fun _ ↦ inferInstance,fun _ ↦ inferInstance,
    fun _ ↦ inferInstance,fun _ ↦ inferInstance,fun i ↦ ?_,fun i j ne y ↦ ?_⟩
  · obtain ⟨x⟩ := he i 0
    exact (target_bound (ha (e i)).1).trans_eq
      (congrArg (finrank k I * ·) (x.restrictScalars k).finrank_eq)
  · have eq : Quotient.mk (atomSetoid (k := k) I) (g (e i)).out =
        Quotient.mk _ (g (e j)).out := Quotient.sound (show Iso (R (e i)) (R (e j)) from ⟨he i j,y⟩)
    rw [Quotient.out_eq,Quotient.out_eq] at eq
    exact ne (e.injective (g.injective eq))

end Ends
end LiftingProblem.BT3.FinitePart
