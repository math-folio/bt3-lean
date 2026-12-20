module
public import LiftingProblem.BT3ExtensionOrbits

/-! # A4. From extensions to a finite problem about subfunctors -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C W : Set (Obj k A)} {X Y Z T U V : Obj k A}
namespace Extension

def FiniteFamilies (C W : Set (Obj k A)) : Prop :=
  ∀ (X : ℕ → Obj k A), (∀ i, X i ∈ C) → ∀ F : ∀ i, Family W (X i),
    (∀ i, Atomic (F i)) → ∃ i j, i ≠ j ∧ Equivalent (F i) (F j)

theorem extensions_finite (w : Wide W) (fin : ¬ InfiniteType W) (f : FiniteFamilies C W) :
    ¬ InfiniteType (Extensions C W) := by
  classical
  rintro ⟨Z,m,a,d⟩
  choose U l r using fun i ↦ (show ∃ U : Submodule A (Z i).V,
    (Z i).sub U ∈ C ∧ (Z i).quot U ∈ W from m i)
  let I := {i | Nontrivial (U i)}
  have inf : I.Infinite := by
    intro bad
    let e := Set.Infinite.natEmbedding _ bad.infinite_compl
    let t := e.trans (Function.Embedding.subtype _)
    refine fin ⟨fun i ↦ Z (t i),fun i ↦ ?_,fun i ↦ a _,fun i j n ↦ d _ _ (t.injective.ne n)⟩
    have z : U (t i) = ⊥ := Classical.byContradiction fun ne ↦
      (e i).property (Submodule.nontrivial_iff_ne_bot.mpr ne)
    have g := r (t i)
    rw [z] at g
    exact w.iso g (Submodule.quotEquivOfEqBot _ rfl)
  let e := Set.Infinite.natEmbedding _ inf
  let t := e.trans (Function.Embedding.subtype _)
  let X := fun i ↦ (Z (t i)).sub (U (t i))
  let p : ∀ i, (X i).V →ₗ[A] (Z (t i)).V := fun i ↦ (U (t i)).subtype
  have q (i) : (Z (t i)).quot (range (p i)) ∈ W := by
    change (Z (t i)).quot (range (U (t i)).subtype) ∈ W
    rw [Submodule.range_subtype]
    exact r _
  have inj (i) : Injective (p i) := (U (t i)).subtype_injective
  have nt (i) : Nontrivial (X i).V := (e i).property
  obtain ⟨i,j,n,ij⟩ := f X (fun i ↦ l _) (fun i ↦ image W (p i))
    (fun i ↦ atomic_image (a _) (inj i) (nt i) (q i))
  exact d _ _ (t.injective.ne n) (reflect_iso (a _) (a _) (inj i) (inj j) (nt i) (q i) (q j) ij)

/-- Remaining A5 / ST input. NF is proved separately for the application. -/
def SubfunctorStep (k : Type u) [Field k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A],
    ∀ C W : Set (Obj k A), Torsion C → Wide W → (∀ T ∈ W, Orth C T) →
    ¬ InfiniteType C → ¬ InfiniteType W → NF C W → FiniteFamilies C W

theorem extension_of_subfunctor (step : SubfunctorStep k) : ExtensionStep k :=
  fun A _ _ _ no C W t w o a b ↦ extensions_finite w b
    (step A C W t w o a b (finite_orbits w b no o))

end Extension
end LiftingProblem.BT3.FinitePart

namespace LiftingProblem.BT3
open FinitePart.Extension
universe u

theorem general_of_subfunctor (k : Type u) [Field k]
    (step : ∀ (S : Type u) [Field S] [IsSepClosed S] [Infinite S],
      ¬ PerfectField S → SubfunctorStep S) : General k :=
  general_of_extensions k fun S _ _ _ n ↦ extension_of_subfunctor (step S n)

end LiftingProblem.BT3
