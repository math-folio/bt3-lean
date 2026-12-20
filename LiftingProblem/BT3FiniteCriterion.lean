module
public import LiftingProblem.BT3FlagSpace
public import LiftingProblem.BT3Perfect

/-! # A1. Positive dimension difference, and the remaining finite-type implication -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap
universe u
variable {k A B : Type u} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
open Filter

variable {Z : Type u} [AddCommGroup Z] [Module k Z]
open TensorProduct
variable [Module A Z] [IsScalarTower k A Z] {I : Ideal A}

variable {X Y : Type u} [AddCommGroup X] [AddCommGroup Y] [Module k X] [Module k Y]
  [Module A X] [Module A Y] [IsScalarTower k A X] [IsScalarTower k A Y]

def difference (k A X Y : Type u) [Field k] [Ring A] [Algebra k A] [AddCommGroup X]
    [AddCommGroup Y] [Module k X] [Module k Y] [Module A X] [Module A Y]
    [IsScalarTower k A X] [IsScalarTower k A Y] : ℤ :=
  (finrank k (Module.End A X) : ℤ) +
    (finrank k (Module.End A Y) + (finrank k X : ℤ) * finrank k Y) - finrank k (cycles k A X Y)

abbrev weight (k : Type u) [Field k] [Algebra k A] (I : Ideal A)
    (Z : Type u) [AddCommGroup Z] [Module k Z] [Module A Z] [IsScalarTower k A Z] :=
  difference k A (Upper I Z) (lower I Z)

theorem weight_eq [Module.Finite k Z] (I : Ideal A) :
    weight k I Z = (finrank k (flag k I Z) : ℤ) - finrank k (shifts k I Z) := by
  rw [Splitting.flag_dimension,Splitting.shifts_dimension]
  simp only [weight,difference,Nat.cast_add,Nat.cast_mul]

theorem weight_positive [Infinite k] [Module.Finite k A] [Module.Finite k Z] [Nontrivial Z]
    (no : ¬ InfiniteLayer k A) (I : Ideal A) : 0 < weight k I Z := by
  rw [weight_eq,sub_pos]
  exact Int.ofNat_lt.mpr (positive no I)

theorem weight_upper [Module.Finite k A] [Module.Finite k Z] (h : Brick A Z) (I : Ideal A) :
    weight k I Z ≤ finrank k Z := by
  rw [weight_eq,sub_le_iff_le_add',← Nat.cast_add]
  exact Int.ofNat_le.mpr (brick_upper I h)

def Discrete (k A : Type u) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∀ d, ¬ BoundedFamily k A d

def Positive (k : Type u) [Field k] [Algebra k A] (I : Ideal A) : Prop :=
  ∀ (Z : Type u) [AddCommGroup Z] [Module k Z] [Module A Z] [IsScalarTower k A Z]
      [Module.Finite k Z] [Nontrivial Z], 0 < weight k I Z

/-- Unproved finite-type implication for the remaining imperfect case. -/
def FiniteCriterion (k : Type u) [Field k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A], Minimal k A →
    ∀ (I : Ideal A) [I.IsTwoSided], Last I → ¬ RepInfinite k (A ⧸ I) →
    Discrete k A → Positive k I → ¬ RepInfinite k A

theorem last_of_criterion [Infinite k] (step : FiniteCriterion k) : LastStep k :=
  fun A _ _ _ inf m I _ h nf ↦ Classical.byContradiction fun bad ↦
    have no := mt layer_iff_bounded.mp bad
    step A m I h nf (fun d p ↦ bad ⟨d,p⟩) (fun _ _ _ _ _ _ _ ↦ weight_positive no I) inf

end LiftingProblem.BT3.FinitePart

namespace LiftingProblem.BT3
open FinitePart
universe u

theorem general_of_finite_criterion (k : Type u) [Field k]
    (step : ∀ (S : Type u) [Field S] [IsSepClosed S] [Infinite S],
      ¬ PerfectField S → FiniteCriterion S) : General k :=
  general_of_imperfect_layers k fun S _ _ _ h ↦ layer_of_last (last_of_criterion (step S h))

end LiftingProblem.BT3
