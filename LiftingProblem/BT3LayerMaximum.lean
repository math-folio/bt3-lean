module
public import LiftingProblem.BT3Parameter

/-! # Both cardinality statements from a single layer on one side -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3
open Parameter Module TensorProduct Matrix Cardinal
universe u
variable {k A E n J : Type u} [Field k] [Ring A] [Algebra k A] [Fintype n] [DecidableEq n]
    [Field E] [Algebra k E] [Algebra.IsSeparable k E]

theorem stationary_of_op (h : Stationary k Aᵐᵒᵖ n) : Stationary k A n := by
  intro μ
  let ν := (Matrix.transposeAlgEquiv n k (RatFunc k)).symm.toAlgHom.comp (AlgHom.op μ)
  obtain ⟨F,u,e⟩ := h ν
  apply Similar.symm
  refine ⟨Fᵀ,(Matrix.isUnit_transpose F).mpr u,fun a ↦ ?_⟩
  have eq : F * (μ a)ᵀ.map (right k) = (μ a)ᵀ.map (left k) * F := e (MulOpposite.op a)
  simpa only [Matrix.transpose_map,Matrix.transpose_mul,Matrix.transpose_transpose] using
    congrArg Matrix.transpose eq.symm

variable [Module.Finite k A]

theorem maximum_of_motion (h : ¬ Stationary k A n) (ι : Type u) [Infinite ι] :
    Triple.Maximum k A ι := by
  classical
  obtain ⟨m,fm,dm,μ,hm,h₁,h₂⟩ := minimal (Free.chooseBasis k A) ⟨n,_,_,h⟩
  obtain ⟨_,_,_,_,_,⟨D⟩⟩ := Block.moving_of_minimal μ (fun F e u ↦ hm ⟨F,u,e⟩) h₁ h₂
  exact D.maximum ι

theorem of_layer (layer : InfiniteLayer E (E ⊗[k] A)) :
    (∀ (ι : Type u) [Infinite ι], Triple.Maximum k A ι ∧ Triple.Maximum k Aᵐᵒᵖ ι) ∧
    Large k A ∧ Large k Aᵐᵒᵖ := by
  obtain ⟨n,J,_,_,_,⟨D⟩⟩ := parameterStep k E A layer
  have h : ¬ Stationary k Aᵐᵒᵖ n := fun st ↦
    let ⟨F,u,e⟩ := stationary_of_op st D.μ
    D.moves F (fun j ↦ e (D.b j)) u
  exact ⟨fun ι _ ↦ ⟨D.maximum ι,maximum_of_motion h ι⟩,
    large_of_maximum D.maximum,large_of_maximum (maximum_of_motion h)⟩

theorem general_of_sepClosed_layers (k : Type u) [Field k]
    (step : ∀ (S : Type u) [Field S] [IsSepClosed S], LayerStep S) :
    General k :=
  general_of_fixed_layer k (SeparableClosure k) (step _)

end LiftingProblem.BT3
