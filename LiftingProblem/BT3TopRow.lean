module
public import LiftingProblem.BT3GraphTest

/-! # B1. Filling the matrix space from the top right entry -/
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

structure Bimodule (L R : Subalgebra k (Square D 3)) (S : Submodule k (Square D 3)) : Prop where
  source : HasShift L
  target : HasShift R
  left : ∀ x ∈ R, ∀ y ∈ S, x * y ∈ S
  right : ∀ x ∈ S, ∀ y ∈ L, x * y ∈ S

def down (D : Type u) [Field D] : Square D 3 := mat 0 1 1 0

theorem down_left (x : Square D 3) (j : Fin 3) :
    (down D * x) 0 j = 0 ∧ (down D * x) 1 j = x 0 j ∧ (down D * x) 2 j = x 1 j := by
  simp [down,mat,Matrix.mul_apply,Fin.sum_univ_three]

theorem down_right (x : Square D 3) (i : Fin 3) :
    (x * down D) i 0 = x i 1 ∧ (x * down D) i 1 = x i 2 ∧ (x * down D) i 2 = 0 := by
  simp [down,mat,Matrix.mul_apply,Fin.sum_univ_three]

namespace Bimodule
variable (h : Bimodule L R S)
include h

theorem scale_row {x : Square D 3} (m : x ∈ S) (t : D) :
    ∃ y ∈ S, ∀ i, y 0 i = t * x 0 i := by
  obtain ⟨u,v,w,a⟩ := h.target.lifts t
  exact ⟨_,h.left _ a _ m,fun i ↦ by simp [mat,Matrix.mul_apply,Fin.sum_univ_three]⟩

theorem top_row {x : Square D 3} (m : x ∈ S) (ne : x 0 2 ≠ 0) (f : Fin 3 → D) :
    ∃ y ∈ S, ∀ i, y 0 i = f i := by
  have adjust (t : D) : ∃ y ∈ S, y 0 2 = t := by
    obtain ⟨y,q,e⟩ := h.scale_row m (t / x 0 2)
    exact ⟨y,q,(e 2).trans (div_mul_cancel₀ t ne)⟩
  obtain ⟨y,q,e⟩ := adjust (f 2)
  obtain ⟨z,r,u⟩ := adjust (f 1 - y 0 1)
  obtain ⟨w,s,v⟩ := adjust (f 0 - (y 0 0 + z 0 1))
  have act (a) (b : a ∈ S) : a * down D ∈ S := h.right _ b _ h.source.shift
  refine ⟨_,S.add_mem (S.add_mem q (act _ r)) (act _ (act _ s)),fun i ↦ ?_⟩
  fin_cases i
  · change y 0 0 + (z * down D) 0 0 + (w * down D * down D) 0 0 = f 0
    rw [(down_right z 0).1,(down_right _ 0).1,(down_right w 0).2.1,v,add_sub_cancel]
  · change y 0 1 + (z * down D) 0 1 + (w * down D * down D) 0 1 = f 1
    rw [(down_right z 0).2.1,(down_right _ 0).2.1,(down_right w 0).2.2,u,add_zero,add_sub_cancel]
  · change y 0 2 + (z * down D) 0 2 + (w * down D * down D) 0 2 = f 2
    rw [(down_right z 0).2.2,(down_right _ 0).2.2,e,add_zero,add_zero]

theorem all {x : Square D 3} (m : x ∈ S) (ne : x 0 2 ≠ 0) (y : Square D 3) : y ∈ S := by
  obtain ⟨a,p,e⟩ := h.top_row m ne (y 0)
  obtain ⟨b,q,f⟩ := h.top_row m ne (fun j ↦ y 1 j - a 1 j)
  obtain ⟨c,r,g⟩ := h.top_row m ne (fun j ↦ y 2 j - (a 2 j + b 1 j))
  have act (a) (b : a ∈ S) : down D * a ∈ S := h.left _ h.target.shift _ b
  have eq : a + down D * b + down D * (down D * c) = y := by
    apply Matrix.ext
    intro i j
    rw [Matrix.add_apply,Matrix.add_apply]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [(down_left b j).1,(down_left _ j).1,add_zero,add_zero,e]
    · rw [(down_left b j).2.1,(down_left _ j).2.1,(down_left c j).1,f,add_zero,add_sub_cancel]
    · rw [(down_left b j).2.2,(down_left _ j).2.2,(down_left c j).2.1,g,add_sub_cancel]
  exact eq ▸ S.add_mem (S.add_mem p (act _ q)) (act _ (act _ r))

end Bimodule
end Direct
end Extension
end LiftingProblem.BT3.FinitePart
