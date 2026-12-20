module
public import LiftingProblem.BT3GridCompare

/-! # B1 and B2. Shape and the induced order on stages -/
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

def OrderedCharts (ra : ResidueAction C W B U) (m : Indecomposable A U.V) :=
  (∀ (ι : Type) (M : ι → Obj k A) (H : ∀ i, Family W (M i)) (mems : ∀ i, M i ∈ C)
    (n : ι → ℕ) (w : ∀ i, Chart ra m (mems i) (H i) (n i)), Distinct B H →
    let _ := (test_field m).toField
    (∀ i j, Grid.Regular (radicalBox w i j)) ∧ IsStrictOrder _ (precedes w) ∧
    ∀ i a b, precedes w ⟨i,a⟩ ⟨i,b⟩ ↔ a < b) ∧
  ∀ (X Y : Obj k A) (a : X ∈ C) (b : Y ∈ C) (F : Family W X) (G : Family W Y),
    AtomicOn B F → AtomicOn B G → ¬ IsoOn B F G →
    ∀ (s : Chart ra m a F 3) (t : Chart ra m b G 3) (i j : Fin 3),
      let _ := (test_field m).toField
      Grid.Live (s.space t) j i ∨ Grid.Live (t.space s) i j

def GridStep (k : Type u) [Field k] [IsSepClosed k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A],
    ∀ C W B : Set (Obj k A), Torsion C → Wide W → B ⊆ W →
    ∀ U ∈ W, ∀ (m : Indecomposable A U.V) (ra : ResidueAction C W B U),
    FiniteOn C W B → FiberNF C W B U → Width ra m → Cross ra m → OrderedCharts ra m →
    (∀ X, ∀ a : X ∈ C, ∀ F : Family W X, AtomicOn B F → Nontrivial (Fiber B F U) →
      Types (cornerAction B F U) (action ra a m F) ∧
      (finrank k (Head (corner B F)) = finrank k (Residue U) →
        Short (cornerAction B F U) (action ra a m F) (test_field m) (actions_commute ra a m F))) →
    FiberFinite C W B U

theorem cross_of_grid [Infinite k] (step : GridStep k) : CrossStep k :=
  fun A _ _ _ C W B t w l U v m ra fin nf wid cr loc ↦
    step A C W B t w l U v m ra fin nf wid cr
      ⟨fun _ _ _ _ _ w d ↦ ⟨boxes w d t nf,stages w d t nf,same_chain w d t nf⟩,
       fun _ _ _ _ _ _ f g ne s u ↦ s.comparable u t nf f g ne⟩ loc

end Extension
end LiftingProblem.BT3.FinitePart

namespace LiftingProblem.BT3
open FinitePart.Extension
universe u

theorem general_of_grid (k : Type u) [Field k]
    (step : ∀ (S : Type u) [Field S] [IsSepClosed S] [Infinite S],
      ¬ PerfectField S → GridStep S) : General k :=
  general_of_cross k fun S _ _ _ n ↦ cross_of_grid (step S n)

end LiftingProblem.BT3

