module
public import LiftingProblem.BT3Antichain

/-! # B. Simultaneous restriction on distinct indecomposables -/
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
variable [IsSepClosed k] {ra : ResidueAction C W B U} {m : Indecomposable A U.V}
    {a : X ∈ C}

theorem level_exists (p : Nontrivial (Fiber B F U))
    (w : Types (cornerAction B F U) (action ra a m F)) :
    Nonempty (Position ra a m F) := by
  rcases w.2 with ⟨_,_,i,h⟩ | ⟨z,_⟩
  · have := (test_field m).nontrivial
    obtain ⟨Q,e⟩ := h ⊤ ⟨fun _ _ _ ↦ Submodule.mem_top,fun _ _ _ ↦ Submodule.mem_top⟩ top_ne_bot
    obtain ⟨s,_⟩ := level_of_step
      ⟨fun _ _ _ ↦ Submodule.mem_top,fun _ _ _ ↦ Submodule.mem_top⟩ e finrank_pos
    exact ⟨s⟩
  · exact ⟨level_of_killed z _⟩

def Width (ra : ResidueAction C W B U) (m : Indecomposable A U.V) :=
  ∀ {ι : Type} [Fintype ι] {M : ι → Obj k A} {H : ∀ i, Family W (M i)}
    (members : ∀ i, M i ∈ C), Distinct B H →
    ∀ s : ∀ i, Position ra (members i) m (H i),
      (∀ i j, i ≠ j → Misses (s i) (s j)) →
      (∑ i, cost B (H i) U) < 4

theorem width [Infinite k] [Module.Finite k A] (t : Torsion C)
    (nf : FiberNF C W B U) (ra : ResidueAction C W B U) (m : Indecomposable A U.V) :
    Width ra m :=
  fun _ e s h ↦ antichain t nf e s h

omit [IsSepClosed k] in
theorem unit_cost (l d : ℕ) (pl : 0 < l) (pd : 0 < d) : 1 ≤ max l d / min l d :=
  (Nat.le_div_iff_mul_le (lt_min pl pd)).mpr (by rw [one_mul]; exact min_le_max)

theorem at_most_three {ι : Type} [Fintype ι] {M : ι → Obj k A}
    {H : ∀ i, Family W (M i)} {members : ∀ i, M i ∈ C}
    (lim : Width ra m) (e : Distinct B H) (s : ∀ i, Position ra (members i) m (H i))
    (h : ∀ i j, i ≠ j → Misses (s i) (s j)) : Fintype.card ι ≤ 3 := by
  have := (test_field m).nontrivial
  have b : ∑ _ : ι, 1 ≤ ∑ i, cost B (H i) U := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have := (corner_field (e.atom i)).nontrivial
    exact unit_cost _ _ finrank_pos finrank_pos
  have t := b.trans_lt (lim members e s h)
  simpa using (Nat.le_of_lt_succ t)

end Direct
end Extension
end LiftingProblem.BT3.FinitePart
