module
public import LiftingProblem.BT3Grid

/-! # B1. Strict shifts in a three by three box -/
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

variable {x : Square D 3}
def Exceptional (S : Submodule k (Square D 3)) : Prop :=
  (∀ x ∈ S, x 0 2 ≠ 0 → ∀ i j, Free S i j) ∧
  (∀ x ∈ S, x 0 1 ≠ 0 → x 1 2 ≠ 0 → ∀ i, Free S i i) ∧
  ((∀ x ∈ S, Lower x) → (∃ x ∈ S, ∀ i, x i i ≠ 0) →
    ∃ y ∈ S, y 0 0 = 0 ∧ ∃ j, y j j ≠ 0)

theorem diagonal (h : Closed S) (f : Free S 1 0) (g : Free S 2 1)
    (m : x ∈ S) (a : Lower x) (i : Fin 3) (e : x i i ≠ 0)
    (z : ∀ j, j ≠ i → x j j = 0) : Free S i i := by
  have b := h.bottom m (fun v ↦ e (v ▸ rfl))
  refine h.scalar.isolate m e fun r s p ↦ ?_
  rcases lt_trichotomy r s with u | u | u
  · exact Or.inl (a _ _ u)
  · subst s; exact Or.inl (z _ (p.elim id id))
  rcases one_of_three r with rfl | rfl | rfl <;> rcases one_of_three s with rfl | rfl | rfl <;>
    first | exact Or.inr f | exact Or.inr g | exact Or.inr b | omega

theorem sides (h : Closed S) (b : Exceptional S) (m : x ∈ S) (z : x 0 2 = 0)
    (n : x 0 1 ≠ 0 ∨ x 1 2 ≠ 0) :
    Free S 1 0 ∧ Free S 2 1 ∧ Free S 1 1 ∧
      (x 0 1 ≠ 0 → Free S 0 0) ∧ (x 1 2 ≠ 0 → Free S 2 2) := by
  obtain ⟨f,g⟩ := h.off m z n
  have l : Lower (down D * x) := by
    intro i j u
    rcases one_of_three i with rfl | rfl | rfl
    · exact (down_left _ _).1
    · rw [show j = 2 by omega,(down_left _ _).2.1,z]
    omega
  have r : Lower (x * down D) := by
    intro i j u
    rcases one_of_three j with rfl | rfl | rfl
    · omega
    · rw [show i = 0 by omega,(down_right _ _).2.1,z]
    exact (down_right _ _).2.2
  have a := diagonal h f g (h.left _ m) l
  have c := diagonal h f g (h.right _ m) r
  refine ⟨f,g,?_⟩
  by_cases e : x 0 1 = 0
  · have p := n.resolve_left (not_not.mpr e)
    refine ⟨c 1 (by rwa [(down_right _ _).2.1]) ?_,fun v ↦ (v e).elim,
      fun _ ↦ a 2 (by rwa [(down_left _ _).2.2]) ?_⟩
    · intro j u
      rcases one_of_three j with rfl | rfl | rfl
      · exact (down_right _ _).1.trans e
      · contradiction
      exact (down_right _ _).2.2
    · intro j u
      rcases one_of_three j with rfl | rfl | rfl
      · exact (down_left _ _).1
      · exact (down_left _ _).2.1.trans e
      contradiction
  by_cases v : x 1 2 = 0
  · refine ⟨a 1 (by rwa [(down_left _ _).2.1]) ?_,
      fun _ ↦ c 0 (by rwa [(down_right _ _).1]) ?_,fun p ↦ (p v).elim⟩
    · intro j u
      rcases one_of_three j with rfl | rfl | rfl
      · exact (down_left _ _).1
      · contradiction
      exact (down_left _ _).2.2.trans v
    · intro j u
      rcases one_of_three j with rfl | rfl | rfl
      · contradiction
      · exact (down_right _ _).2.1.trans v
      exact (down_right _ _).2.2
  have t := b.2.1 x m e v
  exact ⟨t 1,fun _ ↦ t 0,fun _ ↦ t 2⟩

theorem lower_middle (h : Closed S) (b : Exceptional S)
    (low : ∀ x ∈ S, Lower x) (m : x ∈ S) (n : x 1 1 ≠ 0) :
    Free S 1 0 ∧ Free S 2 1 := by
  apply h.middle m (low _ m) n
  by_cases y : x 0 0 = 0
  · exact Or.inl y
  by_cases z : x 2 2 = 0
  · exact Or.inr (Or.inl z)
  have a (i) : x i i ≠ 0 := by rcases one_of_three i with rfl | rfl | rfl
                               · exact y
                               · exact n
                               · exact z
  obtain ⟨w,p,o,j,e⟩ := b.2.2 low ⟨x,m,a⟩
  right; right
  by_cases u : w 1 1 = 0
  · have t : j = 2 := by rcases one_of_three j with rfl | rfl | rfl <;> first | contradiction | rfl
    subst j
    exact Or.inr (h.unit_right p (low _ p) e (Or.inl u))
  exact Or.inl (h.middle p (low _ p) u (Or.inl o)).1


theorem spread (h : Closed S) (b : Exceptional S) : Spread S := by
  by_cases a : ∃ x ∈ S, x 0 2 ≠ 0
  · obtain ⟨x,m,z⟩ := a
    exact fun _ _ _ _ _ ↦ ⟨fun _ _ ↦ b.1 _ m z _ _,fun _ _ ↦ b.1 _ m z _ _⟩
  push Not at a
  have col (x) (m : x ∈ S) :
      (x 0 0 ≠ 0 ∨ x 1 1 ≠ 0 → Free S 1 0) ∧
      (x 2 2 ≠ 0 ∨ x 1 1 ≠ 0 → Free S 2 1) := by
    by_cases w : ∀ y ∈ S, Lower y
    · by_cases v : x 1 1 = 0
      · exact ⟨fun p ↦ h.unit_left m (w _ m) (p.resolve_right (not_not.mpr v)) (Or.inl v),
          fun p ↦ h.unit_right m (w _ m) (p.resolve_right (not_not.mpr v)) (Or.inl v)⟩
      have t := lower_middle h b w m v
      exact ⟨fun _ ↦ t.1,fun _ ↦ t.2⟩
    have y : ∃ v ∈ S, v 0 1 ≠ 0 ∨ v 1 2 ≠ 0 := by
      by_contra! z
      apply w
      intro v m i j l
      rcases one_of_three i with rfl | rfl | rfl <;> rcases one_of_three j with rfl | rfl | rfl <;>
        first | exact (z _ m).1 | exact (z _ m).2 | exact a _ m | omega
    obtain ⟨v,e,n⟩ := y
    have t := h.off e (a _ e) n
    exact ⟨fun _ ↦ t.1,fun _ ↦ t.2⟩
  intro x m i j n
  have bot := h.bottom m (fun e ↦ n (e ▸ rfl))
  obtain ⟨u,v⟩ := col x m
  rcases one_of_three i with rfl | rfl | rfl <;> rcases one_of_three j with rfl | rfl | rfl
  · refine ⟨fun r l ↦ ?_,fun _ p ↦ by omega⟩
    rcases one_of_three r with rfl | rfl | rfl
    · omega
    · exact u (Or.inl n)
    · exact bot
  · obtain ⟨_,k,g,f,_⟩ := sides h b m (a _ m) (Or.inl n)
    refine ⟨fun r l ↦ ?_,fun s l ↦ (show s = 0 by omega).symm ▸ f n⟩
    rcases one_of_three r with rfl | rfl | rfl
    · omega
    · exact g
    · exact k
  · exact (n (a x m)).elim
  · exact ⟨fun r l ↦ (show r = 2 by omega).symm ▸ bot,fun _ p ↦ by omega⟩
  · exact ⟨fun r l ↦ (show r = 2 by omega).symm ▸ v (.inr n),
      fun s l ↦ (show s = 0 by omega).symm ▸ u (.inr n)⟩
  · obtain ⟨k,_,g,_,f⟩ := sides h b m (a _ m) (Or.inr n)
    exact ⟨fun r l ↦ (show r = 2 by omega).symm ▸ f n,fun s l ↦ by
      rcases one_of_three s with rfl | rfl | rfl
      · exact k
      · exact g
      omega⟩
  · exact ⟨fun _ p ↦ by omega,fun _ p ↦ by omega⟩
  · exact ⟨fun _ p ↦ by omega,fun s l ↦ (show s = 0 by omega).symm ▸ bot⟩
  · exact ⟨fun _ p ↦ by omega,fun s l ↦ by
      rcases one_of_three s with rfl | rfl | rfl
      · exact bot
      · exact v (.inl n)
      omega⟩

end Grid
end Direct
end Extension
end LiftingProblem.BT3.FinitePart
