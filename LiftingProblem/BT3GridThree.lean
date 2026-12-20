module
public import LiftingProblem.BT3GridShift

/-! # B1. The exceptional supports of three-step maps -/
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
namespace Direct
open LiftingProblem.BT3.FinitePart.Subspace.Triangle
variable {D : Type u} [Field D] [Algebra k D]
    {L R : Subalgebra k (Square D 3)} {S T : Submodule k (Square D 3)}

namespace Grid

variable {W₀ : Fin 2 → Fin 2 → Submodule k (Square D 3)}

theorem free_middle (h : Bimodule L R S) (u : Closed S)
    (p : ∀ x ∈ S, ∀ y ∈ T, x*y ∈ R) {v : D} (b : mat 0 0 0 v ∈ T) (n : v ≠ 0)
    {x : Square D 3} (m : x ∈ S) (e : x 0 2 = 0) (a : x 0 1 ≠ 0) (c : x 1 2 ≠ 0) :
    ∀ i, Free S i i := by
  have full : ∀ t j y z, mat t j y z ∈ R := by
    refine (coupled_or_full h.target).resolve_left fun d ↦ ?_
    have w := d _ (p x m _ b) (by simp [Matrix.mul_apply,Fin.sum_univ_three,mat,e])
    simp [Matrix.mul_apply,Fin.sum_univ_three,mat,c,n] at w
  obtain ⟨f,g⟩ := u.off m e (Or.inl a)
  have j : Free S 1 1 := by
    refine u.scalar.isolate (h.left _ (full 0 1 0 0) _ m) ?_ ?_
    · simpa [Matrix.mul_apply,Fin.sum_univ_three,mat] using a
    intro i j ne
    rcases one_of_three i with rfl | rfl | rfl <;> rcases one_of_three j with rfl | rfl | rfl <;>
      first | exact Or.inr f | (simp at ne; done) |
        (left; simp [Matrix.mul_apply,Fin.sum_univ_three,mat,e])
  intro i
  rcases one_of_three i with rfl | rfl | rfl
  · refine u.scalar.isolate (u.right _ m) ?_ ?_
    · rwa [(down_right _ _).1]
    intro i j' ne
    rcases one_of_three i with rfl | rfl | rfl <;> rcases one_of_three j' with rfl | rfl | rfl <;>
      first | exact Or.inr f | exact Or.inr g | exact Or.inr (u.bottom m (fun y ↦ a (y ▸ rfl))) |
        exact Or.inr j | (simp at ne; done) | (left; simp [Matrix.mul_apply,Fin.sum_univ_three,down,mat,e])
  · exact j
  · refine u.scalar.isolate (u.left _ m) ?_ ?_
    · rwa [(down_left _ _).2.2]
    intro i j' ne
    rcases one_of_three i with rfl | rfl | rfl <;> rcases one_of_three j' with rfl | rfl | rfl <;>
      first | exact Or.inr f | exact Or.inr g | exact Or.inr (u.bottom m (fun y ↦ a (y ▸ rfl))) |
        exact Or.inr j | (simp at ne; done) | (left; simp [Matrix.mul_apply,Fin.sum_univ_three,down,mat,e])

theorem three_spread [Infinite D] (nf : Diagram W₀) (h : Bimodule L R (W₀ 1 0))
    (g : Bimodule R L (W₀ 0 1))
    (p : ∀ x ∈ W₀ 1 0, ∀ y ∈ W₀ 0 1, y*x ∈ L ∧ x*y ∈ R ∧ StrictLower (y*x)) :
    Spread (W₀ 1 0) := by
  have u : Closed (W₀ 1 0) :=
    ⟨fun _ m ↦ cross_smul nf h g p m,h.left _ h.target.shift,
      fun x m ↦ h.right x m _ h.source.shift⟩
  apply spread u
  refine ⟨fun x m a _ _ _ ↦ h.all m a _,?_,?_⟩
  · intro x m a c
    by_cases z : ∃ y ∈ W₀ 1 0, y 0 2 ≠ 0
    · obtain ⟨y,q,b⟩ := z
      exact fun _ _ ↦ h.all q b _
    push Not at z
    have ex : ∃ y ∈ W₀ 0 1, y ≠ 0 := by
      by_contra! v
      exact four_lines nf z v
    obtain ⟨y,q,b⟩ := ex
    obtain ⟨v,n,o⟩ := g.extract q b
    exact free_middle h u (fun _ r _ s ↦ (p _ r _ s).2.1) o n m (z _ m) a c
  · rintro l ⟨x,m,a⟩
    exact diagonal_graph nf (fun y q i ↦ reverse_strict (l _ m) a (p x m y q).2.2 i i le_rfl)

end Grid
end Direct
end Extension
end LiftingProblem.BT3.FinitePart
