module
public import LiftingProblem.BT3GridRelation

/-! # B1. Exhaustive alternatives and exact membership -/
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

inductive Shape : {p n : ℕ} → Submodule k (Matrix (Fin p) (Fin n) D) → Prop
  | units {p n : ℕ} {M : Submodule k (Matrix (Fin p) (Fin n) D)}
      (h : ∀ i j, ¬ Bound M i j) : Shape M
  | line {p n : ℕ} {M : Submodule k (Matrix (Fin p) (Fin n) D)}
      (i r : Fin p) (j s : Fin n) (u : i ≠ r)
      (a : Bound M i j) (b : Bound M r s)
      (all : ∀ t v, Bound M t v → (t = i ∧ v = j) ∨ (t = r ∧ v = s))
      (rel : ∃ d : D, d ≠ 0 ∧ ∀ x ∈ M, x r s = d * x i j) : Shape M
  | plane {S : Submodule k (Square D 3)} (a : Plane S) : Shape S

theorem classify_grid (h : Moves M) (sc : Scaling M) (hp : p ≤ 3) (hn : n ≤ 3)
    (g : p = 3 → n = 3 → (∀ i : Fin p, ∀ j : Fin n, i.val = j.val → Bound M i j) → Shape M) : Shape M := by
  by_cases u : ∀ i j, ¬ Bound M i j
  · exact .units u
  push Not at u
  obtain ⟨i,j,a⟩ := u
  obtain ⟨r,s,b,v⟩ := a.other sc
  have l : i ≠ r := fun e ↦ v.elim (· e.symm) (· ((h.unique a b).mp e).symm)
  by_cases o : ∀ t z, Bound M t z → (t = i ∧ z = j) ∨ (t = r ∧ z = s)
  · exact .line i r j s l a b o (sc.line a b o)
  push Not at o
  obtain ⟨t,z,c,m,q⟩ := o
  have v : i ≠ t := fun e ↦ m e.symm ((h.unique c a).mp e.symm)
  have w : r ≠ t := fun e ↦ q e.symm ((h.unique c b).mp e.symm)
  obtain ⟨y,x,f,d,k⟩ := h.third hp hn a b c l v w
  apply g y x
  intro u e he
  rcases (show u = i ∨ u = r ∨ u = t by omega) with rfl|rfl|rfl
  · rwa [show e = j by omega]
  · rwa [show e = s by omega]
  rwa [show e = z by omega]

theorem small_shape (h : Moves M) (sc : Scaling M) (hp : p ≤ 3) (hn : n ≤ 3)
    (s : p < 3 ∨ n < 3) : Shape M := classify_grid h sc hp hn (fun a b ↦ by omega)

theorem large_shape (h : Moves S) (sc : Scaling S) (g : GraphTest S) : Shape S :=
  classify_grid h sc le_rfl le_rfl fun _ _ a ↦ .plane (h.plane sc g (fun i ↦ a i i rfl))

theorem membership (x : Matrix (Fin p) (Fin n) D) :
    x ∈ M ↔ (∀ i j, ¬ Live M i j → x i j = 0) ∧
      ∃ y ∈ M, ∀ i j, Bound M i j → x i j = y i j := by
  constructor
  · exact fun m ↦ ⟨fun i j u ↦ by by_contra e; exact u ⟨x,m,e⟩,x,m,fun _ _ _ ↦ rfl⟩
  rintro ⟨a,y,b,e⟩
  apply (M.sub_mem_iff_left b).mp
  rw [Matrix.matrix_eq_sum_single (x-y)]
  refine M.sum_mem fun i _ ↦ M.sum_mem fun j _ ↦ ?_
  by_cases f : Free M i j
  · exact f _
  have t : x i j = y i j := by
    by_cases l : Live M i j
    · exact e i j ⟨l,f⟩
    rw [a i j l]
    exact Eq.symm (by by_contra n; exact l ⟨y,b,n⟩)
  simp [t]

structure Regular (M : Submodule k (Matrix (Fin p) (Fin n) D)) : Prop where
  scaling : Scaling M
  moves : Moves M
  shape : Shape M

end Grid
end Direct
end Extension
end LiftingProblem.BT3.FinitePart
