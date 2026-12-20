module
public import LiftingProblem.BT3LayerMaximum

/-! # Third Brauer–Thrall over a perfect field, including finite fields -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3
open Module
universe u

/-- Classical second Brauer–Thrall theorem over an algebraically closed field,
one dimension only. See Bongartz, arXiv:1611.02017v5, §2.1 Definition 1
and §5.1 Theorems 5 and 6(i), on the simples k[T]/(T-a), a ∈ k.
No assumption or conclusion about infinite-dimensional modules. -/
axiom Literature.bt2_closed (k A : Type u) [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
    [Module.Finite k A] (h : RepInfinite k A) :
    ∃ (d : ℕ) (X : k → Type u) (_ : ∀ i, AddCommGroup (X i)) (_ : ∀ i, Module k (X i))
      (_ : ∀ i, Module A (X i)) (_ : ∀ i, IsScalarTower k A (X i)),
      (∀ i, Module.Finite k (X i)) ∧ (∀ i, finrank k (X i) = d) ∧
      (∀ i, Indecomposable A (X i)) ∧ ∀ i j, i ≠ j → ¬ Nonempty (X i ≃ₗ[A] X j)

theorem closed_layer (S : Type u) [Field S] [IsAlgClosed S] : LayerStep S :=
  fun B _ _ _ h ↦
    let e := Infinite.natEmbedding S
    let ⟨d,X,g,m,n,t,f,r,i,a⟩ := Literature.bt2_closed S B h
    ⟨d,fun j ↦ X (e j),fun j ↦ g (e j),fun j ↦ m (e j),fun j ↦ n (e j),fun j ↦ t (e j),
      fun j ↦ f (e j),fun j ↦ r (e j),fun j ↦ i (e j),fun _ _ ne ↦ a _ _ (e.injective.ne ne)⟩

theorem general_perfect (k : Type u) [Field k] [PerfectField k] : General k :=
  general_of_fixed_layer k (AlgebraicClosure k) (closed_layer _)

theorem general_charZero (k : Type u) [Field k] [CharZero k] : General k :=
  general_perfect k

theorem general_finite (k : Type u) [Field k] [Finite k] : General k :=
  general_perfect k

/-- The remaining case in the route via separable closure. -/
theorem general_of_imperfect_layers (k : Type u) [Field k]
    (step : ∀ (S : Type u) [Field S] [IsSepClosed S] [Infinite S], ¬ PerfectField S → LayerStep S) :
    General k := by
  apply general_of_sepClosed_layers
  intro S _ _
  by_cases h : PerfectField S
  · exact closed_layer S
  · have : Infinite S := ⟨fun f ↦ h (by infer_instance)⟩
    exact step S h

end LiftingProblem.BT3
