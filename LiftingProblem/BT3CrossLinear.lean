module
public import LiftingProblem.BT3ChartPair

/-! # B1. Closure under all residue scalars for distinct matching types -/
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

variable (s : Chart ra m a F n) (t : Chart ra m b G p)
variable [Module.Finite k A]

theorem small_diagonal (h : n < 3) (z : Residue U) :
    Matrix.diagonal (fun _ : Fin n ↦ z) ∈ s.space s := by
  apply (s.same _).mpr
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · exact ⟨0,Matrix.ext fun i _ ↦ Fin.elim0 i⟩
  · have e : Matrix.diagonal (fun _ : Fin 1 ↦ z) = Matrix.of (fun _ _ ↦ z) :=
      Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; rfl
    rw [e]
    exact s.shift.all_one _ _ _
  · have e : Matrix.diagonal (fun _ : Fin 2 ↦ z) = Shift.two z 0 :=
      Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
    rw [e]
    exact s.shift.all_two _ _ _ _

include s in
theorem size [Infinite k] (tor : Torsion C) (nf : FiberNF C W B U)
    (f : AtomicOn B F) : n ≤ 3 := by
  by_cases u : n = 0
  · omega
  have := (test_field m).nontrivial
  have := (corner_field f).nontrivial
  have pos : 0 < finrank k (Residue U) := finrank_pos
  have dim : finrank k (Fiber B F U) = n * finrank k (Residue U) := by
    simpa only [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      using s.shift.coords.finrank_eq
  have : Nontrivial (Fiber B F U) := finrank_pos_iff.mp
    (dim.trans_gt (Nat.mul_pos (Nat.pos_of_ne_zero u) pos))
  obtain ⟨v,y,h,_⟩ := costs (corner_field f) (test_field m) (actions_commute ra a m F)
  have z := h.left_le.trans_lt (test_bound tor ra a m nf f v y)
  rw [dim,show 4*finrank k (Head (corner B F))*finrank k (Residue U) =
    finrank k (Head (corner B F)) * (4*finrank k (Residue U)) by ring] at z
  exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_right pos).mp
    ((Nat.mul_lt_mul_left (show 0 < finrank k (Head (corner B F)) from finrank_pos)).mp z))

theorem cross_linear [Infinite k] (tor : Torsion C) (nf : FiberNF C W B U)
    (f : AtomicOn B F) (g : AtomicOn B G) (ne : ¬ IsoOn B F G)
    (x : Matrix (Fin p) (Fin n) (Residue U)) (hx : x ∈ s.space t) (z : Residue U) :
    z • x ∈ s.space t := by
  rcases (t.size tor nf g).eq_or_lt with rfl | y
  · rcases (s.size tor nf f).eq_or_lt with rfl | y
    · exact s.three_scalars t tor nf f g ne x hx z
    · let _ := (test_field m).toField
      rw [Matrix.smul_eq_mul_diagonal]
      exact s.compose s t (s.small_diagonal y z) hx
  · rw [Matrix.smul_eq_diagonal_mul]
    exact s.compose t t hx (t.small_diagonal y z)

end Chart
end Direct
end Extension
end LiftingProblem.BT3.FinitePart
