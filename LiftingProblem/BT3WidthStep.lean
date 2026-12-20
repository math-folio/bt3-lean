module
public import LiftingProblem.BT3ShortMatrix

/-! # B1. From the width bound and the corner forms to BT3 -/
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
variable [IsSepClosed k] [Infinite k] [Module.Finite k A]

theorem short_corner (t : Torsion C) (ra : ResidueAction C W B U) (a : X ∈ C)
    (m : Indecomposable A U.V) (nf : FiberNF C W B U)
    (atF : AtomicOn B F) (nonzero : Nontrivial (Fiber B F U))
    (eq : finrank k (Head (corner B F)) = finrank k (Residue U)) :
    Short (cornerAction B F U) (action ra a m F) (test_field m) (actions_commute ra a m F) :=
  Limit.short (test_bound t ra a m nf atF) (corner_field atF) (test_field m)
    (actions_commute ra a m F) eq

def WidthStep (k : Type u) [Field k] [IsSepClosed k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A],
    ∀ C W B : Set (Obj k A), Torsion C → Wide W → B ⊆ W →
    ∀ U ∈ W, ∀ (m : Indecomposable A U.V) (ra : ResidueAction C W B U),
    FiniteOn C W B → FiberNF C W B U → Width ra m →
    (∀ X, ∀ a : X ∈ C, ∀ F : Family W X, AtomicOn B F → Nontrivial (Fiber B F U) →
      Types (cornerAction B F U) (action ra a m F) ∧
      (finrank k (Head (corner B F)) = finrank k (Residue U) →
        Short (cornerAction B F U) (action ra a m F) (test_field m) (actions_commute ra a m F))) →
    FiberFinite C W B U

theorem flags_of_width (step : WidthStep k) : FlagStep k :=
  fun A _ _ _ C W B t w l U v m ra fin nf loc ↦
    step A C W B t w l U v m ra fin nf (width t nf ra m) (fun X a F h p ↦
      ⟨loc X a F h p,short_corner t ra a m nf h p⟩)

end Extension
end LiftingProblem.BT3.FinitePart

namespace LiftingProblem.BT3
open FinitePart.Extension
universe u

theorem general_of_width (k : Type u) [Field k]
    (step : ∀ (S : Type u) [Field S] [IsSepClosed S] [Infinite S],
      ¬ PerfectField S → WidthStep S) : General k :=
  general_of_flags k fun S _ _ _ n ↦ flags_of_width (step S n)

end LiftingProblem.BT3
