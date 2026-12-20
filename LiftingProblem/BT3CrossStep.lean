module
public import LiftingProblem.BT3CrossLinear

/-! # B1. Coordinatized matching types in the subspace problem -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C W : Set (Obj k A)} {X Y Z T U V : Obj k A}
namespace Extension
variable {B : Set (Obj k A)} {F : Family W X} {G : Family W Y} {u : X.V →ₗ[A] Y.V}
open LiftingProblem.BT3.FinitePart.Subspace

open Direct
variable [IsSepClosed k]

def Cross (ra : ResidueAction C W B U) (m : Indecomposable A U.V) : Prop :=
  ∀ (X Y : Obj k A) (a : X ∈ C) (b : Y ∈ C) (F : Family W X) (G : Family W Y),
    AtomicOn B F → AtomicOn B G → ¬ IsoOn B F G →
    ∀ n p, ∀ (s : Chart ra m a F n) (t : Chart ra m b G p),
      ∀ x ∈ s.space t, ∀ z : Residue U, z • x ∈ s.space t

def CrossStep (k : Type u) [Field k] [IsSepClosed k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A],
    ∀ C W B : Set (Obj k A), Torsion C → Wide W → B ⊆ W →
    ∀ U ∈ W, ∀ (m : Indecomposable A U.V) (ra : ResidueAction C W B U),
    FiniteOn C W B → FiberNF C W B U → Width ra m → Cross ra m →
    (∀ X, ∀ a : X ∈ C, ∀ F : Family W X, AtomicOn B F → Nontrivial (Fiber B F U) →
      Types (cornerAction B F U) (action ra a m F) ∧
      (finrank k (Head (corner B F)) = finrank k (Residue U) →
        Short (cornerAction B F U) (action ra a m F) (test_field m) (actions_commute ra a m F))) →
    FiberFinite C W B U

theorem width_of_cross [Infinite k] (step : CrossStep k) : WidthStep k :=
  fun A _ _ _ C W B t w l U v m ra fin nf wid loc ↦
    step A C W B t w l U v m ra fin nf wid
      (fun _ _ _ _ _ _ f g ne _ _ s u ↦ s.cross_linear u t nf f g ne) loc

end Extension
end LiftingProblem.BT3.FinitePart

namespace LiftingProblem.BT3
open FinitePart.Extension
universe u

theorem general_of_cross (k : Type u) [Field k]
    (step : ∀ (S : Type u) [Field S] [IsSepClosed S] [Infinite S],
      ¬ PerfectField S → CrossStep S) : General k :=
  general_of_width k fun S _ _ _ n ↦ width_of_cross (step S n)

end LiftingProblem.BT3
