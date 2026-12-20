module
public import LiftingProblem.BT3FiberChoice

/-! # B. The residual subspace problem as the input to BT3 -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C W : Set (Obj k A)} {X Y Z T U V : Obj k A}
namespace Extension
variable {B : Set (Obj k A)} {F : Family W X} {G : Family W Y} {u : X.V →ₗ[A] Y.V}

def FiberArrow (L : Piece B F U) (M : Piece B G U) (u : X.V →ₗ[A] Y.V) :=
  ∃ h : Seen B F G u, ∀ x ∈ L.carrier, fiberMap h U x ∈ M.carrier

def FiberIso (L : Piece B F U) (M : Piece B G U) :=
  ∃ e : X.V ≃ₗ[A] Y.V, FiberArrow L M e.toLinearMap ∧ FiberArrow M L e.symm.toLinearMap

def FiberAtomic (L : Piece B F U) : Prop :=
  Nontrivial X.V ∧ ∀ v : Module.End A X.V, FiberArrow L L v → v.comp v = v →
    v = 0 ∨ v = LinearMap.id

def FiberNF (C W B : Set (Obj k A)) (U : Obj k A) : Prop :=
  ∀ X ∈ C, ∀ F : Family W X, ∀ L : ℕ → Piece B F U,
    ∃ i j, i ≠ j ∧ FiberIso (L i) (L j)

def FiberFinite (C W B : Set (Obj k A)) (U : Obj k A) : Prop :=
  ∀ (X : ℕ → Obj k A), (∀ i, X i ∈ C) → ∀ (F : ∀ i, Family W (X i))
    (L : ∀ i, Piece B (F i) U),
    (∀ i, FiberAtomic (L i)) → ∃ i j, i ≠ j ∧ FiberIso (L i) (L j)

theorem fiber_nf (l : B ⊆ W) (m : U ∈ W) (nf : PointNF C W B U) : FiberNF C W B U := by
  intro X a F L
  obtain ⟨i,j,n,e,f,g⟩ := nf X a F (fun i ↦ (L i).choice l m)
  refine ⟨i,j,n,e,?_,?_⟩
  · have h := arrow_iff.mp f
    rw [Piece.recover,Piece.recover] at h
    exact h
  · have h := arrow_iff.mp g
    rw [Piece.recover,Piece.recover] at h
    exact h

theorem point_of_fiber (fin : FiberFinite C W B U) : PointFinite C W B U := by
  intro X a F L h
  obtain ⟨i,j,n,e,f,g⟩ := fin X a F (fun i ↦ (L i).piece)
    (fun i ↦ ⟨(h i).1,fun v t ↦ (h i).2 v (arrow_iff.mpr t)⟩)
  exact ⟨i,j,n,e,arrow_iff.mpr f,arrow_iff.mpr g⟩

/-- The remaining subspace theorem, stated in the quotient spaces. -/
def FiberStep (k : Type u) [Field k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A],
    ∀ C W B : Set (Obj k A), Torsion C → Wide W → B ⊆ W →
    ∀ U ∈ W, Indecomposable A U.V → ResidueAction C W B U →
    IsField (Residue U) →
    (∀ X ∈ C, ∀ F : Family W X, AtomicOn B F →
      IsField ((corner B F) ⧸ Ring.jacobson (corner B F))) →
    FiniteOn C W B → FiberNF C W B U → FiberFinite C W B U

theorem one_point_of_fiber [IsSepClosed k] (step : FiberStep k) : OnePointStep k :=
  fun A _ _ _ C W B t w l U m a r fin nf ↦ point_of_fiber
    (step A C W B t w l U m a r (test_field a) (fun _ _ _ d ↦ corner_field d) fin
      (fiber_nf l m nf))

end Extension
end LiftingProblem.BT3.FinitePart

namespace LiftingProblem.BT3
open FinitePart.Extension
universe u

theorem general_of_fiber (k : Type u) [Field k]
    (step : ∀ (S : Type u) [Field S] [IsSepClosed S] [Infinite S],
      ¬ PerfectField S → FiberStep S) : General k :=
  general_of_subspace k fun S _ _ _ n ↦ one_point_of_fiber (step S n)

end LiftingProblem.BT3
