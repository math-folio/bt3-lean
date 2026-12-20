module
public import LiftingProblem.BT3WalkStep

/-! # B3. Isolating a two-entry direction in a line or plane -/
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

variable {i r : Fin p} {j s : Fin n}

def Two (M : Submodule k (Matrix (Fin p) (Fin n) D)) (i : Fin p) (j : Fin n)
    (r : Fin p) (s : Fin n) :=
  ∃ x ∈ M, x i j ≠ 0 ∧ x r s ≠ 0 ∧
    ∀ a b, x a b ≠ 0 → (a = i ∧ b = j) ∨ (a = r ∧ b = s)

theorem Two.symm (h : Two M i j r s) : Two M r s i j :=
  let ⟨x,m,a,b,k⟩ := h
  ⟨x,m,b,a,fun i j n ↦ (k i j n).symm⟩

theorem two_of_support (h : Scaling M) (b : Bound M i j) {x} (m : x ∈ M)
    (t : x i j ≠ 0) (o : ∀ a c, Bound M a c → x a c ≠ 0 →
      (a = i ∧ c = j) ∨ (a = r ∧ c = s)) : Two M i j r s := by
  obtain ⟨y,l,w,e⟩ := clean m
  have u : y i j ≠ 0 := by rwa [e i j b.2]
  have v (a c) (f : y a c ≠ 0) := o a c (w.bound l f) (by rwa [← e a c (w.bound l f).2])
  refine ⟨y,l,u,?_,v⟩
  intro z
  refine b.2 (h.isolate l u fun a c p ↦ Or.inl ?_)
  by_contra k
  rcases v a c k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp at p
  exact k z

theorem plane_two (h : Moves S) (sc : Scaling S) (q : Plane S) {i j : Fin 3}
    (ne : i ≠ j) : Two S i i j j := by
  obtain ⟨u,d,e,a,b,v,w⟩ := q
  have t (i j k : Fin 3) (c : ∀ s, s = i ∨ s = j ∨ s = k)
      (x) (m : x ∈ S) (y : x i i ≠ 0) (z : x k k = 0) : Two S i i j j := by
    refine two_of_support sc (u i) m y ?_
    intro r s f n
    have eq : r = s := (h.unique f (u s)).mpr rfl
    subst s
    rcases c r with rfl|rfl|rfl
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
    exact (n z).elim
  have l : Two S 0 0 1 1 := by
    obtain ⟨x,m,y,z⟩ := w e (-d)
    exact t 0 1 2 one_of_three x m (by rwa [y]) (by rw [v x m,y,z]; ring)
  have f : Two S 0 0 2 2 := by
    obtain ⟨x,m,y,z⟩ := w 1 0
    exact t 0 2 1 (by intro; omega) x m (by rw [y]; exact one_ne_zero) z
  have g : Two S 1 1 2 2 := by
    obtain ⟨x,m,y,z⟩ := w 0 1
    exact t 1 2 0 (by intro; omega) x m (by rw [z]; exact one_ne_zero) y
  rcases one_of_three i with rfl|rfl|rfl <;> rcases one_of_three j with rfl|rfl|rfl <;>
    first | exact l | exact l.symm | exact f | exact f.symm | exact g | exact g.symm | contradiction

theorem Regular.two (h : Regular M) (a : Bound M i j) (b : Bound M r s) (e : i ≠ r) :
    Two M i j r s := by
  obtain ⟨sc,m,c⟩ := h
  cases c with
  | units t => exact (t _ _ a).elim
  | line x y z w f g k o _ =>
    obtain ⟨t,l,n⟩ := a.1
    refine two_of_support sc a l n fun u v h _ ↦ ?_
    have p := o _ _ a
    have q := o _ _ b
    have r := o _ _ h
    grind
  | plane q =>
    obtain rfl := (m.unique a (q.1 j)).mpr rfl
    obtain rfl := (m.unique b (q.1 s)).mpr rfl
    exact plane_two m sc q e

end Grid
end Direct
end Extension
end LiftingProblem.BT3.FinitePart
