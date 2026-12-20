module
public import LiftingProblem.BT3MixedFork

/-! # B2. Restrictions on incomparable stages -/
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

structure Exclusions (r : Rows n → Rows n → Prop) : Prop where
  cycle : ∀ {E a b}, Links r E → Avoid E a → Avoid E b → Apart r a b → Tied.{u} E a.1 b.1 → False
  path : ∀ {E a b c d}, Links r E → Avoid E a → Avoid E b → Avoid E c → Avoid E d →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    Tied.{u} E a.1 b.1 → Tied.{u} E a.1 c.1 → Tied.{u} E a.1 d.1 → False
  loops : ∀ {E x a b y c d}, Links r E → LoopAt.{u} r E x a b → LoopAt.{u} r E y c d →
    Disjoint ({x,a,b} : Set (Rows n)) {y,c,d} → Tied.{u} E x.1 y.1 → False
  single : ∀ {E x a b c d}, Links r E → LoopAt.{u} r E x a b →
    (∀ i ∈ ({c,d} : Set (Rows n)), Avoid E i) → Disjoint ({x,a,b} : Set (Rows n)) {c,d} →
    c ≠ d → Tied.{u} E x.1 c.1 → Tied.{u} E x.1 d.1 → False
  fork : ∀ {x y z a b c d}, Fork r x y z a b c d → False

theorem Test.exclusions {D : Type u} [Field D] [Infinite D] {r : Rows n → Rows n → Prop}
    (t : Test D r) : Exclusions.{u} r :=
  ⟨t.no_cycle,t.no_path,t.two_loops,t.loop_lines,t.no_fork⟩

end Direct.Mixed

def MixedTests (ra : ResidueAction C W B U) (m : Indecomposable A U.V) :=
  ∀ (ι : Type) [Fintype ι] (M : ι → Obj k A) (H : ∀ i, Family W (M i)) (mems : ∀ i, M i ∈ C)
    (n : ι → ℕ) (w : ∀ i, Chart ra m (mems i) (H i) (n i)), Distinct B H →
    Mixed.Exclusions.{u} (precedes w)

theorem mixed_tests [Infinite k] [Module.Finite k A] (t : Torsion C) (nf : FiberNF C W B U)
    (ra : ResidueAction C W B U) (m : Indecomposable A U.V) : MixedTests ra m := by
  classical
  intro ι _ M H mems n w d
  let _ := (test_field m).toField
  have : Infinite (Residue U) := Infinite.of_injective (algebraMap k (Residue U))
    (algebraMap k (Residue U)).injective
  exact (Mixed.test w d t nf).exclusions

def MixedStep (k : Type u) [Field k] [IsSepClosed k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A],
    ∀ C W B : Set (Obj k A), Torsion C → Wide W → B ⊆ W →
    ∀ U ∈ W, ∀ (m : Indecomposable A U.V) (ra : ResidueAction C W B U),
    FiniteOn C W B → FiberNF C W B U → Width ra m → Cross ra m → OrderedCharts ra m → MixedTests ra m →
    (∀ X, ∀ a : X ∈ C, ∀ F : Family W X, AtomicOn B F → Nontrivial (Fiber B F U) →
      Types (cornerAction B F U) (action ra a m F) ∧
      (finrank k (Head (corner B F)) = finrank k (Residue U) →
        Short (cornerAction B F U) (action ra a m F) (test_field m) (actions_commute ra a m F))) →
    FiberFinite C W B U

theorem grid_of_mixed [Infinite k] (step : MixedStep k) : GridStep k :=
  fun A _ _ _ C W B t w l U v m ra fin nf wid cr ord loc ↦
    step A C W B t w l U v m ra fin nf wid cr ord (mixed_tests t nf ra m) loc

end Extension
end LiftingProblem.BT3.FinitePart

namespace LiftingProblem.BT3
open FinitePart.Extension
universe u

theorem general_of_mixed (k : Type u) [Field k]
    (step : ∀ (S : Type u) [Field S] [IsSepClosed S] [Infinite S],
      ¬ PerfectField S → MixedStep S) : General k :=
  general_of_grid k fun S _ _ _ n ↦ grid_of_mixed (step S n)

end LiftingProblem.BT3


