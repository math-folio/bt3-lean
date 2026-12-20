module
public import LiftingProblem.BT3OffDiagonal

/-! # B1. Linearity between two three-step types -/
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

theorem Bimodule.bottom (h : Bimodule L R S) {x : Square D 3} (m : x ∈ S) (n : x ≠ 0)
    (t : D) : mat 0 0 0 t ∈ S := by
  obtain ⟨a,e,v⟩ := h.extract m n
  obtain ⟨b,c,z,r⟩ := h.target.lifts (t/a)
  simpa only [Triangle.mul,mul_zero,zero_mul,zero_add,add_zero,div_mul_cancel₀ _ e]
    using h.left _ r _ v

theorem Bimodule.left_scalar (h : Bimodule L R S)
    (f : ∀ a x y z, mat a x y z ∈ R) {x : Square D 3} (m : x ∈ S) (t : D) :
    t • x ∈ S := by
  have eq : mat t 0 0 0 * x = t • x := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_three,mat]
  exact eq ▸ h.left _ (f _ _ _ _) _ m

theorem Bimodule.right_scalar (h : Bimodule L R S)
    (f : ∀ a x y z, mat a x y z ∈ L) {x : Square D 3} (m : x ∈ S) (t : D) :
    t • x ∈ S := by
  have eq : x * mat t 0 0 0 = t • x := by
    apply Matrix.ext
    intro i j
    fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_three,mat,mul_comm]
  exact eq ▸ h.right _ m _ (f _ _ _ _)

theorem Bimodule.one_zero (h : Bimodule L R S) {x : Square D 3} (m : x ∈ S)
    (l : Lower x) {i : Fin 3} (n : x i i = 0) (t : D) : t • x ∈ S := by
  by_cases e : x = 0
  · rw [e,smul_zero]
    exact S.zero_mem
  have a := l 0 1 (by decide)
  have b := l 0 2 (by decide)
  have c := l 1 2 (by decide)
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · obtain ⟨u,r⟩ := core_exists h.target t
    have y : mat t u 0 0 ∈ R := by
      simpa only [Triangle.add,add_zero,zero_add,neg_add_cancel] using
        R.add_mem (show mat t 0 (-u) 0 ∈ R from r) (linked h.target u 0)
    have w : mat t u 0 0 * x = t • x := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_three,mat,n,a,b]
    exact w ▸ h.left _ y _ m
  · obtain ⟨u,r⟩ := core_exists h.target t
    have w : mat t 0 (-u) 0 * x + mat 0 0 0 (u * x 1 0) = t • x := by
      apply Matrix.ext
      intro i j
      rw [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [mat,n,c]
    exact w ▸ S.add_mem (h.left _ (show mat t 0 (-u) 0 ∈ R from r) _ m) (h.bottom m e _)
  · obtain ⟨u,r⟩ := core_exists h.source t
    have w : x * mat t 0 (-u) 0 = t • x := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_three,mat,n,b,c,mul_comm]
    exact w ▸ h.right _ m _ (show mat t 0 (-u) 0 ∈ L from r)


variable {W₀ : Fin 2 → Fin 2 → Submodule k (Square D 3)}

theorem cross_smul [Infinite D] (nf : Diagram W₀) (h : Bimodule L R (W₀ 1 0))
    (g : Bimodule R L (W₀ 0 1))
    (p : ∀ x ∈ W₀ 1 0, ∀ y ∈ W₀ 0 1, y*x ∈ L ∧ x*y ∈ R ∧ StrictLower (y*x))
    {x : Square D 3} (m : x ∈ W₀ 1 0) (t : D) : t • x ∈ W₀ 1 0 := by
  rcases coupled_or_full h.source with a | a
  case inr => exact h.right_scalar a m t
  rcases coupled_or_full h.target with b | b
  case inr => exact h.left_scalar b m t
  by_cases y : ∃ w ∈ W₀ 1 0, w 0 2 ≠ 0
  · obtain ⟨w,q,n⟩ := y
    exact h.all q n _
  push Not at y
  have u : ∃ w ∈ W₀ 0 1, w ≠ 0 := by
    by_contra! no
    exact four_lines nf y no
  obtain ⟨w,q,n⟩ := u
  obtain ⟨v,ne,vw⟩ := g.extract q n
  have low : ∀ z ∈ W₀ 1 0, Lower z := fun z r ↦ forced_lower a b
    (fun x i y j ↦ ⟨(p x i y j).1,(p x i y j).2.1⟩) ne vw r (y z r)
  by_cases nonz : ∀ i, x i i ≠ 0
  · obtain ⟨s,o,z,i,e⟩ := diagonal_graph nf (fun j k l ↦
      reverse_strict (low x m) nonz (p x m j k).2.2 l l le_rfl)
    let r := x i i / s i i
    have v' := h.one_zero o (low s o) z r
    have m' := (W₀ 1 0).sub_mem m v'
    have eq : (x - r • s) i i = 0 := by
      rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,div_mul_cancel₀ _ e,sub_self]
    have w' := h.one_zero m' (low _ m') eq t
    have d := h.one_zero o (low s o) z (t*r)
    rw [mul_smul] at d
    simpa only [smul_sub,sub_add_cancel] using (W₀ 1 0).add_mem w' d
  · push Not at nonz
    obtain ⟨i,o⟩ := nonz
    exact h.one_zero m (low x m) o t

end Direct
end Extension
end LiftingProblem.BT3.FinitePart
