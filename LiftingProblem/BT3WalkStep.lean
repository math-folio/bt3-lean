module
public import LiftingProblem.BT3Walk

/-! # B2. Walk restrictions for every finite family of matching types -/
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

namespace Direct.Mixed
variable {ι : Type} [Fintype ι] {n : ι → ℕ}

structure Restrictions (r : Rows n → Rows n → Prop) : Prop where
  closed : ∀ {x y}, Walk r x y → x.1 = y.1 → x ≠ y → False
  triples : ∀ {x y}, Walk r x y → n x.1 = 3 → n y.1 = 3 → False
  branch : ∀ {x y a b}, Apart r x a → Apart r y b → x.1 = y.1 →
    n x.1 = 3 → n a.1 = 2 → n b.1 = 2 → x = y

theorem restrict_walks {r : Rows n → Rows n → Prop} [IsStrictOrder _ r]
    (e : Exclusions.{u} r) : Restrictions r :=
  ⟨e.no_closed,e.no_triples,e.h4⟩

end Direct.Mixed

def Walks (ra : ResidueAction C W B U) (m : Indecomposable A U.V) :=
  ∀ (ι : Type) [Fintype ι] (M : ι → Obj k A) (H : ∀ i, Family W (M i)) (mems : ∀ i, M i ∈ C)
    (n : ι → ℕ) (w : ∀ i, Chart ra m (mems i) (H i) (n i)), Distinct B H →
    Mixed.Restrictions (precedes w)

theorem walk_restrictions {ra : ResidueAction C W B U} {m : Indecomposable A U.V}
    (o : OrderedCharts ra m) (e : MixedTests ra m) : Walks ra m := by
  intro ι _ M H mems n w d
  have : IsStrictOrder _ (precedes w) := (o.1 ι M H mems n w d).2.1
  exact Mixed.restrict_walks (e ι M H mems n w d)

def WalkStep (k : Type u) [Field k] [IsSepClosed k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A],
    ∀ C W B : Set (Obj k A), Torsion C → Wide W → B ⊆ W →
    ∀ U ∈ W, ∀ (m : Indecomposable A U.V) (ra : ResidueAction C W B U),
    FiniteOn C W B → FiberNF C W B U → Width ra m → Cross ra m → OrderedCharts ra m → MixedTests ra m →
    Walks ra m →
    (∀ X, ∀ a : X ∈ C, ∀ F : Family W X, AtomicOn B F → Nontrivial (Fiber B F U) →
      Types (cornerAction B F U) (action ra a m F) ∧
      (finrank k (Head (corner B F)) = finrank k (Residue U) →
        Short (cornerAction B F U) (action ra a m F) (test_field m) (actions_commute ra a m F))) →
    FiberFinite C W B U

theorem mixed_of_walk (step : WalkStep k) : MixedStep k :=
  fun A _ _ _ C W B t w l U v m ra fin nf wid cr ord ex loc ↦
    step A C W B t w l U v m ra fin nf wid cr ord ex (walk_restrictions ord ex) loc

end Extension
end LiftingProblem.BT3.FinitePart

namespace LiftingProblem.BT3
open FinitePart.Extension
universe u

theorem general_of_walk (k : Type u) [Field k]
    (step : ∀ (S : Type u) [Field S] [IsSepClosed S] [Infinite S],
      ¬ PerfectField S → WalkStep S) : General k :=
  general_of_mixed k fun S _ _ _ n ↦ mixed_of_walk (step S n)

end LiftingProblem.BT3



