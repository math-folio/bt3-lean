module

public import LiftingProblem.BT3Image
public import LiftingProblem.BT3BaseChange

/-! # BT3 for finite-dimensional algebras: the outstanding finite input
and the proof of both cardinal conclusions conditional on that input. -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3
open Module Cardinal TensorProduct
universe u

/-- Unproved here: A–F, H, J and the choice of filtered bases in I1. -/
def FiniteStep (k : Type u) [Field k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A], RepInfinite k A →
    ∃ (n J : Type u) (_ : Fintype n) (_ : DecidableEq n) (_ : Fintype J),
      Nonempty (Block.Moving k A n J)

def Large (k A : Type u) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∀ μ : Cardinal.{u}, ∃ (X : Type u) (_ : AddCommGroup X) (_ : Module k X) (_ : Module A X)
      (_ : IsScalarTower k A X), Indecomposable A X ∧ μ < Module.rank k X ∧ μ < #X

def General (k : Type u) [Field k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A], RepInfinite k A →
    (∀ (ι : Type u) [Infinite ι], Triple.Maximum k A ι ∧ Triple.Maximum k Aᵐᵒᵖ ι) ∧
    Large k A ∧ Large k Aᵐᵒᵖ

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

theorem large_of_maximum (h : ∀ (ι : Type u) [Infinite ι], Triple.Maximum k A ι) :
    Large k A := fun μ ↦
  let κ := 2 ^ max μ ℵ₀
  have hi : μ < κ := (le_max_left _ _).trans_lt (cantor _)
  have : Infinite κ.out := Cardinal.infinite_iff.mpr
    ((le_max_right _ _).trans ((cantor _).le.trans (mk_out κ).ge))
  let ⟨X,add,modK,modA,tower,dim,ind,_⟩ := (h κ.out).1
  ⟨X 0,add _,modK _,modA _,tower _,ind 0,hi.trans_eq ((dim 0).trans (mk_out κ)).symm,
    hi.trans_le ((mk_out κ).ge.trans ((le_max_left _ _).trans (card_of_rank (dim 0)).ge))⟩

theorem FiniteStep.maximum [Module.Finite k A] (step : FiniteStep k) (h : RepInfinite k A)
    (ι : Type u) [Infinite ι] : Triple.Maximum k A ι :=
  let ⟨_,_,_,_,_,⟨D⟩⟩ := step A h
  D.maximum ι

/-- The finite input is an explicit hypothesis, not a literature axiom. -/
theorem general_of_finiteStep (step : FiniteStep k) : General k :=
  fun _ _ _ _ inf ↦
    have op := Opposite.infinite inf
    ⟨fun ι _ ↦ ⟨step.maximum inf ι,step.maximum op ι⟩,
      large_of_maximum (step.maximum inf),large_of_maximum (step.maximum op)⟩

/-- Infinitely many isoclasses in one finite dimension over E. -/
def InfiniteLayer (E B : Type u) [Field E] [Ring B] [Algebra E B] : Prop :=
  ∃ (d : ℕ) (X : ℕ → Type u) (_ : ∀ i, AddCommGroup (X i)) (_ : ∀ i, Module E (X i))
    (_ : ∀ i, Module B (X i)) (_ : ∀ i, IsScalarTower E B (X i)),
    (∀ i, Module.Finite E (X i)) ∧ (∀ i, finrank E (X i) = d) ∧
    (∀ i, Indecomposable B (X i)) ∧ ∀ i j, i ≠ j → ¬ Nonempty (X i ≃ₗ[B] X j)

/-- The remaining input from A–F and J, intended for a separably closed field. -/
def LayerStep (E : Type u) [Field E] : Prop :=
  ∀ (B : Type u) [Ring B] [Algebra E B] [Module.Finite E B],
    RepInfinite E B → InfiniteLayer E B

/-- The remaining parameter construction, H and part of I1.
The intended extension is a separable closure of k. -/
def ParameterStep (k E : Type u) [Field k] [Field E] [Algebra k E] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A],
    InfiniteLayer E (E ⊗[k] A) →
    ∃ (n J : Type u) (_ : Fintype n) (_ : DecidableEq n) (_ : Fintype J),
      Nonempty (Block.Moving k A n J)

theorem finiteStep_of_layer {E : Type u} [Field E] [Algebra k E]
    (layer : LayerStep E) (param : ParameterStep k E) : FiniteStep k :=
  fun A _ _ _ h ↦ param A (layer _ (Descent.infinite E h))

theorem general_of_layer {E : Type u} [Field E] [Algebra k E]
    (layer : LayerStep E) (param : ParameterStep k E) : General k :=
  general_of_finiteStep (finiteStep_of_layer layer param)

end LiftingProblem.BT3
