module
public import LiftingProblem.BT3TorsionSequence

/-! # A4. Remaining extension problem after the two finite-type arguments -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

def Extensions (C W : Set (Obj k A)) :=
  {Z : Obj k A | ∃ U : Submodule A Z.V, Z.sub U ∈ C ∧ Z.quot U ∈ W}

/-- This implication is still to be proved. -/
def ExtensionStep (k : Type u) [Field k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A], Discrete k A →
    ∀ C W : Set (Obj k A), Torsion C → Wide W → (∀ Y ∈ W, Orth C Y) →
    ¬ InfiniteType C → ¬ InfiniteType W → ¬ InfiniteType (Extensions C W)

theorem First.extensions {C D : Set (Obj k A)} (h : First C D) :
    D = Extensions C (Wall C D) := by
  refine Set.Subset.antisymm (fun _ m ↦ h.sequence m) ?_
  rintro X ⟨U,m,w⟩
  exact h.d.ext X U (h.le m) w.1

theorem brick_of_extensions [Infinite k] (step : ExtensionStep k) : BrickStep k := by
  intro B _ _ _ _ no b inf
  obtain ⟨C,D,h⟩ := first_cover b inf
  obtain ⟨S,s⟩ := h.label
  have n := step B no C (Wall C D) h.c (h.wide s) (fun _ w ↦ w.2) h.fin (h.finite_wall b no)
  exact n (h.extensions ▸ h.inf : InfiniteType (Extensions C (Wall C D)))

end LiftingProblem.BT3.FinitePart

namespace LiftingProblem.BT3
open FinitePart
universe u

theorem general_of_extensions (k : Type u) [Field k]
    (step : ∀ (S : Type u) [Field S] [IsSepClosed S] [Infinite S],
      ¬ PerfectField S → ExtensionStep S) : General k :=
  general_of_brick_step k fun S _ _ _ n ↦ brick_of_extensions (step S n)

end LiftingProblem.BT3
