module

public import LiftingProblem.BT3Image

/-! # I1. The minimality hypothesis on the moving representation -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Block
open Matrix Module
universe u

/-- Every representation over the field L of dimension below d admits a
basis in which every action matrix has entries in k. -/
def SmallConstant (k A L : Type u) [Field k] [Ring A] [Algebra k A] [Field L] [Algebra k L]
    (d : ℕ) : Prop :=
  ∀ (m : Type u) [Fintype m] [DecidableEq m], Fintype.card m < d →
    ∀ ν : A →ₐ[k] Matrix m m L, ∃ (P : Matrix m m L) (C : A → Matrix m m k),
      IsUnit P ∧ ∀ a, ν a * P = P * (C a).map (algebraMap k L)

end LiftingProblem.BT3.Block
