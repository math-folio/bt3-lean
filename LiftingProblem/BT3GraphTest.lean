module
public import LiftingProblem.BT3FourLines

/-! # B1. A diagonal graph with one moving coefficient -/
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
variable {D : Type u} [Field D] [Algebra k D]
    {S : Fin 2 → Fin 2 → Submodule k (Square D 3)}

def diagonalGraph (t : D) : Config D (Fin 2) 3 1 3 :=
  ![![![![1,0,0]], ![![0,0,0]]],
    ![![![0,1,0]], ![![0,1,0]]],
    ![![![0,0,1]], ![![0,0,t]]]]

theorem diagonal_graph [Infinite D] (nf : Diagram S)
    (g : ∀ x ∈ S 0 1, ∀ i, x i i = 0) :
    ∃ x ∈ S 1 0, x 0 0 = 0 ∧ ∃ j, x j j ≠ 0 := by
  let v := Infinite.natEmbedding D
  obtain ⟨p,q,n,r,s,m,h,e⟩ := nf 1 3 (fun i ↦ diagonalGraph (v i))
  choose u a using h
  have diag (i z) : r i i 0 0 z z = (u i).val 0 0 := by rw [a i 0 0 z z le_rfl,ite_eq_left rfl]
  have no (i) : r 0 1 0 0 i i = 0 := g _ (m _ _ _ _) i
  have e0 := e 1 0 0 0
  have e1 := e 1 0 1 1
  have e2 := e 1 0 2 2
  have e3 := e 0 0 1 1
  have e4 := e 0 0 2 2
  simp [Fin.sum_univ_two,Fin.sum_univ_three,diagonalGraph,no,diag] at e0 e1 e2 e3 e4
  refine ⟨_,m 1 0 0 0,e0,?_⟩
  by_contra! z
  rw [z,zero_add,← e3] at e1
  rw [z,zero_add,← e4,e1] at e2
  have nz : (u 0).val 0 0 ≠ 0 := fun a ↦ (u 0).ne_zero
    (Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; exact a)
  exact n (v.injective (mul_left_cancel₀ nz e2))

def Lower (x : Square D 3) := ∀ i j, i < j → x i j = 0
def StrictLower (x : Square D 3) := ∀ i j, i ≤ j → x i j = 0

theorem reverse_strict {x y : Square D 3} (a : Lower x) (b : ∀ i, x i i ≠ 0)
    (t : StrictLower (y*x)) : StrictLower y := by
  have r (i : Fin 3) : y i 2 = 0 := by
    have e := t i 2 (by omega)
    rw [Matrix.mul_apply,Fin.sum_univ_three,a 0 2 (by decide),a 1 2 (by decide),
        mul_zero,mul_zero,zero_add,zero_add] at e
    exact (mul_eq_zero.mp e).resolve_right (b 2)
  have s (i : Fin 3) (h : i ≤ 1) : y i 1 = 0 := by
    have e := t i 1 h
    rw [Matrix.mul_apply,Fin.sum_univ_three,a 0 1 (by decide),r,mul_zero,zero_mul,
      zero_add,add_zero] at e
    exact (mul_eq_zero.mp e).resolve_right (b 1)
  have u : y 0 0 = 0 := by
    have e := t 0 0 le_rfl
    rw [Matrix.mul_apply,Fin.sum_univ_three,s 0 (by decide),r,zero_mul,zero_mul,add_zero,add_zero] at e
    exact (mul_eq_zero.mp e).resolve_right (b 0)
  intro i j h
  fin_cases j
  · change i ≤ 0 at h
    change y i 0 = 0
    exact (show i = 0 by omega).symm ▸ u
  · exact s i h
  · exact r i

end Direct
end Extension
end LiftingProblem.BT3.FinitePart
