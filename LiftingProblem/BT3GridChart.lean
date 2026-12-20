module
public import LiftingProblem.BT3GridShape

/-! # B1. Classification for all distinct matching types -/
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
    {a : X ∈ C} {b : Y ∈ C} {c : Z ∈ C} {n p q : ℕ}
namespace Chart
open Grid
variable (s : Chart ra m a F n) (t : Chart ra m b G p)
variable [Module.Finite k A]

omit [Module.Finite k A] in
theorem shift_mem :
    let _ := (test_field m).toField
    step (Residue U) n ∈ s.space s := by
  let _ := (test_field m).toField
  exact (s.same _).mpr ⟨s.shift.r,Matrix.ext fun i j ↦ s.shift.shift_entry _ _ i j⟩

theorem regular [Infinite k] (tor : Torsion C) (nf : FiberNF C W B U)
    (f : AtomicOn B F) (g : AtomicOn B G) (ne : ¬ IsoOn B F G) :
    let _ := (test_field m).toField
    Regular (s.space t) := by
  let _ := (test_field m).toField
  have sc : Scaling (s.space t) := s.cross_linear t tor nf f g ne
  have hp := t.size tor nf g
  have hn := s.size tor nf f
  by_cases e : p < 3 ∨ n < 3
  · have h := moves_small hp hn e sc (fun _ w ↦ s.compose t t w t.shift_mem)
      (fun _ w ↦ s.compose s t s.shift_mem w)
    exact ⟨sc,h,small_shape h sc hp hn e⟩
  obtain ⟨rfl,rfl⟩ := (show p = 3 ∧ n = 3 by omega)
  have : Infinite (Residue U) := Infinite.of_injective (algebraMap k (Residue U))
    (algebraMap k (Residue U)).injective
  have d := s.pair_diagram t tor nf f g ne
  have h : Moves (s.space t) := three_spread d (s.three_actions t) (t.three_actions s)
    (fun z e w h ↦ ⟨(s.same _).mp (s.compose t s e h),
      (t.same _).mp (t.compose s t h e),s.product_radical t z e w h f g ne⟩)
  refine ⟨sc,h,large_shape h sc ?_⟩
  rintro l ⟨x,m,a⟩
  exact diagonal_graph d (fun y q i ↦ reverse_strict (l _ m) a
    (s.product_radical t x m y q f g ne) i i le_rfl)

def strictSpace : Submodule k (Square (Residue U) n) where
  carrier := {x | x ∈ s.space s ∧ ∀ i j, i ≤ j → x i j = 0}
  zero_mem' := ⟨(s.space s).zero_mem,fun _ _ _ ↦ rfl⟩
  add_mem' := fun {x y} h g ↦ ⟨(s.space s).add_mem h.1 g.1,
    fun i j u ↦ by rw [Matrix.add_apply,h.2 i j u,g.2 i j u,add_zero]⟩
  smul_mem' := fun z x h ↦ ⟨(s.space s).smul_mem z h.1,
    fun i j u ↦ by rw [Matrix.smul_apply,h.2 i j u,smul_zero]⟩

theorem strict_scalars (hn : n ≤ 3) :
    let _ := (test_field m).toField
    Scaling s.strictSpace := by
  let _ := (test_field m).toField
  intro _ x m₁ z
  have u : x ∈ s.space s := m₁.1
  have v : ∀ i j, i ≤ j → x i j = 0 := m₁.2
  refine ⟨?_,fun i j e ↦ by rw [Matrix.smul_apply,v i j e,smul_zero]⟩
  by_cases e : n < 3
  · rw [Matrix.smul_eq_mul_diagonal]; exact s.compose s s (s.small_diagonal e z) u
  obtain rfl : n = 3 := by omega
  have h := s.shift.has_shift (test_field m) (actions_commute ra a m F)
  apply (s.same _).mpr
  have w := (s.same x).mp u
  obtain ⟨d,r,t,a,rfl⟩ := h.only x w
  have : d = 0 := v 0 0 le_rfl
  subst d
  rw [Triangle.smul,smul_zero]
  rcases coupled_or_full h with c | c
  · have eq : r = t := c _ w rfl
    subst t
    exact Triangle.linked h _ _
  exact c _ _ _ _

theorem strict_regular (hn : n ≤ 3) :
    let _ := (test_field m).toField
    Regular s.strictSpace := by
  let _ := (test_field m).toField
  have sc : Scaling s.strictSpace := s.strict_scalars hn
  have l : ∀ y ∈ s.strictSpace, step (Residue U) n * y ∈ s.strictSpace := by
    intro y u
    refine ⟨s.compose s s u.1 s.shift_mem,fun i j h ↦ ?_⟩
    rw [left_apply]
    split
    · exact u.2 _ _ (by simp only [Fin.le_def]; omega)
    rfl
  have r : ∀ y ∈ s.strictSpace, y * step (Residue U) n ∈ s.strictSpace := by
    intro y u
    refine ⟨s.compose s s s.shift_mem u.1,fun i j h ↦ ?_⟩
    rw [right_apply]
    split
    · exact u.2 _ _ (by simp only [Fin.le_def]; omega)
    rfl
  rcases hn.eq_or_lt with rfl|h
  · rw [step_three] at l r
    have g : GraphTest s.strictSpace := by
      rintro _ ⟨x,m,v⟩
      exact (v 0 (m.2 0 0 le_rfl)).elim
    have t : Moves s.strictSpace := spread ⟨sc,l,r⟩
      ⟨fun _ e a ↦ (a (e.2 _ _ (by decide))).elim,
        fun _ e a ↦ (a (e.2 _ _ (by decide))).elim,g⟩
    exact ⟨sc,t,large_shape t sc g⟩
  have w := moves_small hn hn (.inl h) sc l r
  exact ⟨sc,w,small_shape w sc hn hn (.inl h)⟩

end Chart
end Direct
end Extension
end LiftingProblem.BT3.FinitePart
