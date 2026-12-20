module
public import LiftingProblem.BT3LocalCorner

/-! # B. Application to the two endomorphism rings -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C W : Set (Obj k A)} {X Y Z T U V : Obj k A}
namespace Extension
variable {B : Set (Obj k A)} {F : Family W X} {G : Family W Y} {u : X.V →ₗ[A] Y.V}

def corner (B : Set (Obj k A)) (F : Family W X) : Subalgebra k (Module.End A X.V) where
  carrier := {v | Seen B F F v}
  algebraMap_mem' t := fun T _ _ a ↦ (F.spaces T).smul_mem t a
  zero_mem' := fun T _ _ _ ↦ (F.spaces T).zero_mem
  one_mem' := fun _ _ _ a ↦ a
  add_mem' := fun {_ _} a b T m c v ↦ (F.spaces T).add_mem (a T m c v) (b T m c v)
  mul_mem' := fun {_ _} a b T m c v ↦ a T m _ (b T m c v)

theorem corner_connected (a : AtomicOn B F) : Subspace.Connected (corner B F) := by
  intro v e
  exact (a.2 v.val v.property (congrArg Subtype.val e)).imp Subtype.ext Subtype.ext

theorem corner_field [IsSepClosed k] (a : AtomicOn B F) :
    IsField ((corner B F) ⧸ Ring.jacobson (corner B F)) := by
  have : Nontrivial X.V := a.1
  exact Subspace.residue_field k (corner_connected a)

theorem test_connected (m : Indecomposable A U.V) : Subspace.Connected (Module.End A U.V) := by
  intro e t
  have pr : IsCompl (range e) (ker e) := by
    have a : IsCompl (range e) (ker e.rangeRestrict) :=
      LinearMap.isCompl_of_proj fun x ↦ by
        obtain ⟨y,z⟩ := x.property
        exact Subtype.ext (by
          change e x.val = x.val
          rw [← z]
          exact DFunLike.congr_fun t y)
    rwa [ker_rangeRestrict] at a
  rcases m.2 _ _ pr with z | z
  · exact Or.inl (range_eq_bot.mp z)
  · exact Or.inr (LinearMap.ext fun y ↦ (ker_eq_bot.mp z) (DFunLike.congr_fun t y))

theorem test_field [IsSepClosed k] (m : Indecomposable A U.V) :
    IsField (Module.End A U.V ⧸ Ring.jacobson (Module.End A U.V)) := by
  have : Nontrivial U.V := m.1
  exact Subspace.residue_field k (test_connected m)

theorem nonunit_of_radical (U : Obj k A) (n : Nontrivial U.V)
    {p : Module.End A U.V} (a : p ∈ Ring.jacobson (Module.End A U.V)) : ¬ IsUnit p := by
  have : IsArtinianRing (Module.End A U.V) := IsArtinianRing.of_finite k _
  obtain ⟨d,h⟩ := IsArtinianRing.isNilpotent_jacobson (Module.End A U.V)
  have m := Ideal.pow_mem_pow a d
  rw [show Ring.jacobson (Module.End A U.V) ^ d = ⊥ from h] at m
  exact fun e ↦ (e.pow d).ne_zero (Ideal.mem_bot.mp m)

end Extension
end LiftingProblem.BT3.FinitePart
