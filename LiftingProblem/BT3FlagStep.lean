module
public import LiftingProblem.BT3Flag

/-! # B. Connecting the flag theorem to the general conjecture -/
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

variable [IsSepClosed k] [Infinite k] [Module.Finite k A]

theorem fiber_types (t : Torsion C) (ra : ResidueAction C W B U) (a : X ∈ C)
    (m : Indecomposable A U.V) (nf : FiberNF C W B U)
    (atF : AtomicOn B F) (nonzero : Nontrivial (Fiber B F U)) :
    Types (cornerAction B F U) (action ra a m F) := by
  have lim : Limit (cornerAction B F U) (action ra a m F) := test_bound t ra a m nf atF
  apply lim.types (corner_field atF) (test_field m)
  intro r s
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective s
  exact LinearMap.ext (fiber_commute (show Seen B F F r.val from r.property) p)

/-- The remaining global assertion. The local hypotheses are consequences
of fixed-object finiteness by the preceding proof. -/
def FlagStep (k : Type u) [Field k] [IsSepClosed k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A],
    ∀ C W B : Set (Obj k A), Torsion C → Wide W → B ⊆ W →
    ∀ U ∈ W, ∀ (m : Indecomposable A U.V) (ra : ResidueAction C W B U),
    FiniteOn C W B → FiberNF C W B U →
    (∀ X, ∀ a : X ∈ C, ∀ F : Family W X, AtomicOn B F → Nontrivial (Fiber B F U) →
      Types (cornerAction B F U) (action ra a m F)) →
    FiberFinite C W B U

theorem fiber_of_flags (step : FlagStep k) : FiberStep k :=
  fun A _ _ _ C W B t w l U v m ra _ _ fin nf ↦
    step A C W B t w l U v m ra fin nf (fun _ a _ ↦ fiber_types t ra a m nf)

end Extension
end LiftingProblem.BT3.FinitePart

namespace LiftingProblem.BT3
open FinitePart.Extension
universe u

theorem general_of_flags (k : Type u) [Field k]
    (step : ∀ (S : Type u) [Field S] [IsSepClosed S] [Infinite S],
      ¬ PerfectField S → FlagStep S) : General k :=
  general_of_fiber k fun S _ _ _ n ↦ fiber_of_flags (step S n)

end LiftingProblem.BT3
