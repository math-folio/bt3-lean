module
public import LiftingProblem.BT3Multiplicity

/-! # A1. Uniform boundedness and finiteness of bricks -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Ends
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A] {I : Ideal A}

def BrickBound (k A : Type u) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∃ N : ℕ, ∀ Z : Obj k A, Brick A Z.V → Z.dim ≤ N

def BrickFinite (k A : Type u) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∀ X : ℕ → Obj k A, (∀ i, Brick A (X i).V) →
    ∃ i j, i ≠ j ∧ Nonempty ((X i).V ≃ₗ[A] (X j).V)

theorem brick_bound [Module.Finite k A] [I.IsTwoSided] (last : Last I)
    (nf : ¬ RepInfinite k (A ⧸ I)) (no : Discrete k A) (pos : Positive k I) :
    BrickBound k A := by
  classical
  have := finite_atoms nf no
  let _ := Fintype.ofFinite (Types k I)
  have a : ∀ i, Atom I (reps k I i) := fun i ↦ i.out.property
  obtain ⟨N,hn⟩ := DiscreteBound.bounded (matrix (reps k I)) (mass (reps k I))
    (matrix_positive a pos)
  refine ⟨N,fun Z b ↦ ?_⟩
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have : IsSemisimpleModule A (profile I Z).Y.V := Last.semisimple (Z := Z.V) k last
  obtain ⟨x,hx⟩ := vector_of_feasible (feasible_profile last Z)
  have sz := hx.1
  rw [profile_size] at sz
  rw [sz]
  apply hn
  rw [← hx.self_eq,← sz]
  exact weight_upper (k := k) b I

theorem brick_finite (no : Discrete k A) (bound : BrickBound k A) :
    BrickFinite k A := by
  obtain ⟨N,h⟩ := bound
  intro X b
  by_contra! neg
  exact no N ⟨fun i ↦ (X i).V,fun _ ↦ inferInstance,fun _ ↦ inferInstance,fun _ ↦ inferInstance,
    fun _ ↦ inferInstance,fun _ ↦ inferInstance,fun i ↦ h _ (b i),fun i j n e ↦ (neg i j n).false e.some⟩

def BrickStep (k : Type u) [Field k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A], Minimal k A →
    Discrete k A → BrickFinite k A → ¬ RepInfinite k A

theorem criterion_of_brick (step : BrickStep k) : FiniteCriterion k :=
  fun A _ _ _ m _ _ last nf no pos ↦ step A m no (brick_finite no (brick_bound last nf no pos))

end LiftingProblem.BT3.FinitePart

namespace LiftingProblem.BT3
open FinitePart
universe u

theorem general_of_brick_step (k : Type u) [Field k]
    (step : ∀ (S : Type u) [Field S] [IsSepClosed S] [Infinite S],
      ¬ PerfectField S → BrickStep S) : General k :=
  general_of_finite_criterion k fun S _ _ _ n ↦ criterion_of_brick (step S n)

end LiftingProblem.BT3
