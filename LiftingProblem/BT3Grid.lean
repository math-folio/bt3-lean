module
public import LiftingProblem.BT3CrossStep

/-! # B1. Separating a coordinate by row and column shifts -/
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

variable {n p : ℕ} {M : Submodule k (Matrix (Fin p) (Fin n) D)}

def Free (M : Submodule k (Matrix (Fin p) (Fin n) D)) (i : Fin p) (j : Fin n) :=
  ∀ a, Matrix.single i j a ∈ M

def Scaling (M : Submodule k (Matrix (Fin p) (Fin n) D)) :=
  ∀ x ∈ M, ∀ t : D, t • x ∈ M

theorem Scaling.isolate (h : Scaling M) {x : Matrix (Fin p) (Fin n) D} (m : x ∈ M)
    {i : Fin p} {j : Fin n} (a : x i j ≠ 0)
    (e : ∀ r s, r ≠ i ∨ s ≠ j → x r s = 0 ∨ Free M r s) : Free M i j := by
  let u := fun z : Fin p × Fin n ↦ Matrix.single z.1 z.2 (x z.1 z.2)
  have sum : (∑ z, u z) = x := by
    rw [Fintype.sum_prod_type]
    exact (Matrix.matrix_eq_sum_single x).symm
  have b : ∑ z ∈ Finset.univ.erase (i,j), u z ∈ M := by
    refine M.sum_mem fun z q ↦ ?_
    have t := (Finset.mem_erase.mp q).1
    rcases e z.1 z.2 (not_and_or.mp (fun e ↦ t (Prod.ext e.1 e.2))) with w | w
    · simp only [u,w,Matrix.single_zero,M.zero_mem]
    · exact w _
  have c := Finset.add_sum_erase Finset.univ u (Finset.mem_univ (i,j))
  have d : Matrix.single i j (x i j) ∈ M :=
    (M.add_mem_iff_left b).mp ((c.trans sum).symm ▸ m)
  intro y
  have g := h _ d (y / x i j)
  rwa [Matrix.smul_single,smul_eq_mul,div_mul_cancel₀ _ a] at g

structure Closed (S : Submodule k (Square D 3)) : Prop where
  scalar : Scaling S
  left : ∀ y ∈ S, down D * y ∈ S
  right : ∀ y ∈ S, y * down D ∈ S

def Spread (S : Submodule k (Square D 3)) :=
  ∀ x ∈ S, ∀ i j, x i j ≠ 0 →
    (∀ r, i < r → Free S r j) ∧ (∀ s, s < j → Free S i s)

variable {x : Square D 3}

theorem Closed.bottom (h : Closed S) (m : x ∈ S) (e : x ≠ 0) : Free S 2 0 := by
  obtain ⟨y,v,w,b⟩ := last_nonzero (down D * ·) (· ∈ S) h.left
    (fun z ↦ by rw [← mul_assoc,← mul_assoc,down_cube,zero_mul]) m e
  obtain ⟨z,⟨r,u⟩,a,l⟩ := last_nonzero (· * down D) (fun y ↦ y ∈ S ∧ down D * y = 0)
    (fun _ p ↦ ⟨h.right _ p.1,by rw [← mul_assoc,p.2,zero_mul]⟩)
    (fun z ↦ by rw [mul_assoc,mul_assoc,← mul_assoc (down D),down_cube,mul_zero]) ⟨v,b⟩ w
  have o (i j : Fin 3) (g : i ≠ 2 ∨ j ≠ 0) : z i j = 0 := by
    rcases g with g | g
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact (down_left z j).2.1.symm.trans (by rw [u]; rfl)
      · exact (down_left z j).2.2.symm.trans (by rw [u]; rfl)
    · rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
      · exact (down_right z i).1.symm.trans (by rw [l]; rfl)
      · exact (down_right z i).2.1.symm.trans (by rw [l]; rfl)
  apply h.scalar.isolate r _ (fun i j t ↦ Or.inl (o i j t))
  exact fun k ↦ a (Matrix.ext fun i j ↦ by
    by_cases eq : i = 2 ∧ j = 0
    · obtain ⟨rfl,rfl⟩ := eq; exact k
    · exact o i j (not_and_or.mp eq))


theorem one_of_three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

theorem Closed.off (h : Closed S) (m : x ∈ S) (z : x 0 2 = 0)
    (n : x 0 1 ≠ 0 ∨ x 1 2 ≠ 0) : Free S 1 0 ∧ Free S 2 1 := by
  have b := h.bottom m (fun e ↦ by rw [e] at n; simp at n)
  have i (a : x 0 1 ≠ 0) : Free S 2 1 := by
    refine h.scalar.isolate (h.left _ (h.left _ m)) ?_ ?_
    · rwa [(down_left _ _).2.2,(down_left _ _).2.1]
    intro r s p
    rcases one_of_three r with rfl | rfl | rfl
    · exact Or.inl (down_left _ _).1
    · exact Or.inl ((down_left _ _).2.1.trans (down_left _ _).1)
    rcases one_of_three s with rfl | rfl | rfl
    · exact Or.inr b
    · simp at p
    exact Or.inl ((down_left _ _).2.2.trans ((down_left _ _).2.1.trans z))
  have j (a : x 1 2 ≠ 0) : Free S 1 0 := by
    refine h.scalar.isolate (h.right _ (h.right _ m)) ?_ ?_
    · rwa [(down_right _ _).1,(down_right _ _).2.1]
    intro r s p
    rcases one_of_three s with rfl | rfl | rfl
    · rcases one_of_three r with rfl | rfl | rfl
      · exact Or.inl ((down_right _ _).1.trans ((down_right _ _).2.1.trans z))
      · simp at p
      exact Or.inr b
    · exact Or.inl ((down_right _ _).2.1.trans (down_right _ _).2.2)
    exact Or.inl (down_right _ _).2.2
  have u := h.left _ (h.right _ m)
  by_cases p : x 0 1 = 0
  · have q := n.resolve_left (not_not.mpr p)
    refine ⟨j q,h.scalar.isolate u ?_ ?_⟩
    · rwa [(down_left _ _).2.2,(down_right _ _).2.1]
    intro r s a
    rcases one_of_three r with rfl | rfl | rfl <;> rcases one_of_three s with rfl | rfl | rfl <;>
      first | exact Or.inr b | exact Or.inr (j q) | (simp at a; done) |
        (left; simp [down,mat,Matrix.mul_apply,Fin.sum_univ_three,z,p])
  by_cases q : x 1 2 = 0
  · refine ⟨h.scalar.isolate u ?_ ?_,i p⟩
    · rwa [(down_left _ _).2.1,(down_right _ _).1]
    intro r s a
    rcases one_of_three r with rfl | rfl | rfl <;> rcases one_of_three s with rfl | rfl | rfl <;>
      first | exact Or.inr b | exact Or.inr (i p) | (simp at a; done) |
        (left; simp [down,mat,Matrix.mul_apply,Fin.sum_univ_three,z,q])
  exact ⟨j q,i p⟩


theorem Closed.unit_left (h : Closed S) (m : x ∈ S) (a : Lower x)
    (v : x 0 0 ≠ 0) (o : x 1 1 = 0 ∨ Free S 2 1) : Free S 1 0 := by
  have b := h.bottom m (fun e ↦ v (e ▸ rfl))
  refine h.scalar.isolate (h.left _ m) ((down_left x 0).2.1.symm ▸ v) ?_
  intro r s p
  rcases one_of_three r with rfl | rfl | rfl
  · exact Or.inl (down_left _ _).1
  · rcases one_of_three s with rfl | rfl | rfl
    · simp at p
    · exact Or.inl ((down_left _ _).2.1.trans (a _ _ (by decide)))
    · exact Or.inl ((down_left _ _).2.1.trans (a _ _ (by decide)))
  rcases one_of_three s with rfl | rfl | rfl
  · exact Or.inr b
  · rw [(down_left _ _).2.2]; exact o
  exact Or.inl ((down_left _ _).2.2.trans (a _ _ (by decide)))

theorem Closed.unit_right (h : Closed S) (m : x ∈ S) (a : Lower x)
    (v : x 2 2 ≠ 0) (o : x 1 1 = 0 ∨ Free S 1 0) : Free S 2 1 := by
  have b := h.bottom m (fun e ↦ v (e ▸ rfl))
  refine h.scalar.isolate (h.right _ m) ((down_right x 2).2.1.symm ▸ v) ?_
  intro r s p
  rcases one_of_three s with rfl | rfl | rfl
  · rcases one_of_three r with rfl | rfl | rfl
    · exact Or.inl ((down_right _ _).1.trans (a _ _ (by decide)))
    · rw [(down_right _ _).1]; exact o
    exact Or.inr b
  · rcases one_of_three r with rfl | rfl | rfl
    · exact Or.inl ((down_right _ _).2.1.trans (a _ _ (by decide)))
    · exact Or.inl ((down_right _ _).2.1.trans (a _ _ (by decide)))
    simp at p
  exact Or.inl (down_right _ _).2.2

theorem Closed.middle (h : Closed S) (m : x ∈ S) (a : Lower x)
    (v : x 1 1 ≠ 0) (o : x 0 0 = 0 ∨ x 2 2 = 0 ∨ Free S 1 0 ∨ Free S 2 1) :
    Free S 1 0 ∧ Free S 2 1 := by
  have b := h.bottom m (fun e ↦ v (e ▸ rfl))
  have j (q : x 0 0 = 0 ∨ Free S 1 0) : Free S 2 1 := by
    refine h.scalar.isolate (h.left _ m) ?_ ?_
    · rwa [(down_left _ _).2.2]
    intro r s p
    rcases one_of_three r with rfl | rfl | rfl
    · exact Or.inl (down_left _ _).1
    · rw [(down_left _ _).2.1]
      by_cases n : s = 0
      · subst s; exact q
      exact Or.inl (a _ _ (by omega))
    rcases one_of_three s with rfl | rfl | rfl
    · exact Or.inr b
    · simp at p
    exact Or.inl ((down_left _ _).2.2.trans (a _ _ (by decide)))
  have i (q : x 2 2 = 0 ∨ Free S 2 1) : Free S 1 0 := by
    refine h.scalar.isolate (h.right _ m) ?_ ?_
    · rwa [(down_right _ _).1]
    intro r s p
    rcases one_of_three s with rfl | rfl | rfl
    · rcases one_of_three r with rfl | rfl | rfl
      · exact Or.inl ((down_right _ _).1.trans (a _ _ (by decide)))
      · simp at p
      exact Or.inr b
    · rw [(down_right _ _).2.1]
      by_cases n : r = 2
      · subst r; exact q
      exact Or.inl (a _ _ (by omega))
    exact Or.inl (down_right _ _).2.2
  have l : Free S 1 0 := o.elim (fun e ↦ i (.inr (j (.inl e))))
    (fun e ↦ e.elim (fun u ↦ i (.inl u)) (fun p ↦ p.elim id (fun y ↦ i (.inr y))))
  exact ⟨l,j (.inr l)⟩

end Grid
end Direct
end Extension
end LiftingProblem.BT3.FinitePart
