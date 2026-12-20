module
public import LiftingProblem.BT3GridPad

/-! # B1. Ordering the entries that cannot be separated -/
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

def Moves (M : Submodule k (Matrix (Fin p) (Fin n) D)) :=
  ∀ x ∈ M, ∀ i j, x i j ≠ 0 →
    (∀ r, i < r → Free M r j) ∧ (∀ s, s < j → Free M i s)

def Live (M : Submodule k (Matrix (Fin p) (Fin n) D)) (i : Fin p) (j : Fin n) :=
  ∃ x ∈ M, x i j ≠ 0

def Bound (M : Submodule k (Matrix (Fin p) (Fin n) D)) (i : Fin p) (j : Fin n) :=
  Live M i j ∧ ¬ Free M i j

theorem Free.live {i j} (e : Free M i j) : Live M i j :=
  ⟨_,e 1,by simp⟩

theorem moves_small (hp : p ≤ 3) (hn : n ≤ 3) (s : p < 3 ∨ n < 3)
    (h : Scaling M) (l : ∀ y ∈ M, step D p * y ∈ M) (r : ∀ y ∈ M, y * step D n ∈ M) :
    Moves M := by
  intro x a i j v
  have u := spread (padded_closed hp hn h l r) (small s) (pad k x)
    ⟨x,a,rfl⟩ (row hp i) (col hn j) (by rwa [inside])
  exact ⟨fun z t ↦ recover hp hn z j (u.1 _ (by simp [row,t])),
    fun z t ↦ recover hp hn i z (u.2 _ (by simpa [col]))⟩

variable {i r : Fin p} {j s : Fin n}

theorem Moves.south (h : Moves M) (e : Live M i j) (a : i < r) (b : s ≤ j) : Free M r s := by
  obtain ⟨x,m,u⟩ := e
  have f := (h x m i j u).1 r a
  rcases b.eq_or_lt with rfl | t
  · exact f
  obtain ⟨y,v,w⟩ := f.live
  exact (h y v _ _ w).2 _ t

theorem Moves.order (h : Moves M) (e : Bound M i j) (f : Bound M r s) : i < r ↔ j < s := by
  constructor
  · exact fun a ↦ lt_of_not_ge fun b ↦ f.2 (h.south e.1 a b)
  intro a
  apply lt_of_not_ge
  intro b
  rcases b.eq_or_lt with rfl | b
  · obtain ⟨y,v,w⟩ := f.1
    exact e.2 ((h y v _ _ w).2 _ a)
  exact e.2 (h.south f.1 b a.le)

theorem Moves.unique (h : Moves M) (e : Bound M i j) (f : Bound M r s) : i = r ↔ j = s := by
  have a := h.order e f
  have b := h.order f e
  omega

def Clean (M : Submodule k (Matrix (Fin p) (Fin n) D)) (x : Matrix (Fin p) (Fin n) D) :=
  ∀ i j, Free M i j → x i j = 0

theorem clean {x : Matrix (Fin p) (Fin n) D} (m : x ∈ M) :
    ∃ y ∈ M, Clean M y ∧ ∀ i j, ¬ Free M i j → y i j = x i j := by
  classical
  let z := Matrix.of fun i j ↦ if Free M i j then x i j else 0
  have a : z ∈ M := by
    rw [Matrix.matrix_eq_sum_single z]
    refine M.sum_mem fun i _ ↦ M.sum_mem fun j _ ↦ ?_
    by_cases e : Free M i j
    · exact e _
    simp [z,e]
  exact ⟨x-z,M.sub_mem m a,fun i j h ↦ by simp [z,h],fun i j h ↦ by simp [z,h]⟩

theorem Clean.bound {x : Matrix (Fin p) (Fin n) D} (c : Clean M x) (m : x ∈ M)
    (e : x i j ≠ 0) : Bound M i j := ⟨⟨x,m,e⟩,fun a ↦ e (c i j a)⟩

end Grid
end Direct
end Extension
end LiftingProblem.BT3.FinitePart
