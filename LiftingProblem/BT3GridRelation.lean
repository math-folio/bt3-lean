module
public import LiftingProblem.BT3GridOrder

/-! # B1. Relations on two or three linked coordinates -/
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

variable {i r t : Fin p} {j s v : Fin n}

theorem Bound.other (h : Scaling M) (a : Bound M i j) :
    ∃ r s, Bound M r s ∧ (r ≠ i ∨ s ≠ j) := by
  obtain ⟨x,m,u⟩ := a.1
  by_contra! e
  refine a.2 (h.isolate m u fun r s l ↦ ?_)
  by_cases b : x r s = 0
  · exact Or.inl b
  exact Or.inr (by by_contra c; obtain ⟨rfl,rfl⟩ := e _ _ ⟨⟨x,m,b⟩,c⟩; simp at l)

theorem Moves.third (h : Moves M) (hp : p ≤ 3) (hn : n ≤ 3)
    (a : Bound M i j) (b : Bound M r s) (c : Bound M t v)
    (w : i ≠ r) (u : i ≠ t) (z : r ≠ t) :
    p = 3 ∧ n = 3 ∧ i.val = j.val ∧ r.val = s.val ∧ t.val = v.val := by
  have h₁ := h.order a b
  have h₂ := h.order b a
  have h₃ := h.order a c
  have h₄ := h.order c a
  have h₅ := h.order b c
  have h₆ := h.order c b
  omega

theorem Scaling.normalize (h : Scaling M) (a : Bound M i j) :
    ∃ x ∈ M, x i j = 1 := by
  obtain ⟨x,m,u⟩ := a.1
  exact ⟨_,h _ m (x i j)⁻¹,by simp [u]⟩

theorem Scaling.line (h : Scaling M) (a : Bound M i j) (b : Bound M r s)
    (only : ∀ t v, Bound M t v → (t = i ∧ v = j) ∨ (t = r ∧ v = s)) :
    ∃ d : D, d ≠ 0 ∧ ∀ x ∈ M, x r s = d * x i j := by
  obtain ⟨x,m,u⟩ := h.normalize a
  have e (y) (l : y ∈ M) : y r s = x r s * y i j := by
    have w := M.sub_mem l (h _ m (y i j))
    have q : (y - y i j • x) i j = 0 := by simp [u]
    rw [mul_comm]
    by_contra bad
    refine b.2 (h.isolate w (by simpa using sub_ne_zero.mpr bad) ?_)
    intro t v ne
    by_contra! z
    rcases only _ _ ⟨⟨_,w,z.1⟩,z.2⟩ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact z.1 q
    simp at ne
  obtain ⟨y,t,v⟩ := b.1
  exact ⟨_,fun bad ↦ v (by rw [e _ t,bad,zero_mul]),e⟩

def GraphTest (S : Submodule k (Square D 3)) :=
  (∀ x ∈ S, Lower x) → (∃ x ∈ S, ∀ i, x i i ≠ 0) →
    ∃ y ∈ S, y 0 0 = 0 ∧ ∃ j, y j j ≠ 0

theorem Moves.kernels (h : Moves S) (sc : Scaling S) (g : GraphTest S)
    (a : ∀ i, Bound S i i) :
    ∃ y ∈ S, y 0 0 = 0 ∧ y 1 1 ≠ 0 ∧ y 2 2 ≠ 0 := by
  have lower : ∀ x ∈ S, Lower x := fun x m i j l ↦ by
    by_contra n; exact (a i).2 ((h _ m _ _ n).2 _ l)
  have exist : ∃ y ∈ S, y 0 0 = 0 ∧ ∃ j, y j j ≠ 0 := by
    by_contra! no
    obtain ⟨x,m,b⟩ := sc.normalize (a 0)
    apply (g lower ⟨x,m,?_⟩).elim
    · exact fun y v ↦ v.2.2.elim (fun j t ↦ t (no y v.1 v.2.1 j))
    intro i e
    obtain ⟨y,v,u⟩ := (a i).1
    have z := no _ (S.sub_mem v (sc _ m (y 0 0))) (by simp [b]) i
    apply u
    simpa [e] using z
  obtain ⟨y,m,z,j,u⟩ := exist
  have nz (i : Fin 3) (w : i ≠ 0) : y i i ≠ 0 := by
    intro b
    refine (a j).2 (sc.isolate m u fun r s ne ↦ ?_)
    by_contra! bad
    have eq : r = s := (h.unique ⟨⟨_,m,bad.1⟩,bad.2⟩ (a s)).mpr rfl
    subst s
    have x : j ≠ 0 := fun e ↦ u (e.symm ▸ z)
    have v : j ≠ i := fun e ↦ u (e.symm ▸ b)
    rcases (show r = 0 ∨ r = i by omega) with rfl|rfl
    · exact bad.1 z
    exact bad.1 b
  exact ⟨y,m,z,nz 1 (by decide),nz 2 (by decide)⟩


def Plane (S : Submodule k (Square D 3)) :=
  (∀ i, Bound S i i) ∧ ∃ d e : D, d ≠ 0 ∧ e ≠ 0 ∧
    (∀ x ∈ S, x 2 2 = d * x 0 0 + e * x 1 1) ∧
    ∀ a b : D, ∃ x ∈ S, x 0 0 = a ∧ x 1 1 = b

theorem Moves.plane (h : Moves S) (sc : Scaling S) (g : GraphTest S)
    (a : ∀ i, Bound S i i) : Plane S := by
  obtain ⟨y,m,z,u,v⟩ := h.kernels sc g a
  obtain ⟨x,l,b⟩ := sc.normalize (a 0)
  let w := (y 1 1)⁻¹ • y
  have mw : w ∈ S := sc _ m _
  have w0 : w 0 0 = 0 := by simp [w,z]
  have w1 : w 1 1 = 1 := by simp [w,u]
  let t := x - x 1 1 • w
  have mt : t ∈ S := S.sub_mem l (sc _ mw _)
  have t0 : t 0 0 = 1 := by simp [t,w0,b]
  have t1 : t 1 1 = 0 := by simp [t,w1]
  have zero (q) (n : q ∈ S) (i : Fin 3) (f : ∀ j, j ≠ i → q j j = 0) : q i i = 0 := by
    by_contra ne
    refine (a i).2 (sc.isolate n ne fun r s ne ↦ ?_)
    by_contra! bad
    have eq : r = s := (h.unique ⟨⟨_,n,bad.1⟩,bad.2⟩ (a s)).mpr rfl
    subst s
    exact bad.1 (f _ (ne.elim id id))
  refine ⟨a,t 2 2,w 2 2,?_,by simp [w,u,v],?_,?_⟩
  · intro n
    have q := zero t mt 0 (fun j p ↦ by
      rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl
      · exact t1
      exact n)
    exact one_ne_zero (t0.symm.trans q)
  · intro q n
    have o := zero _ (S.sub_mem n (S.add_mem (sc _ mt (q 0 0)) (sc _ mw (q 1 1)))) 2
      (fun j e ↦ by rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> simp [w0,w1,t0,t1])
    simpa only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      sub_eq_zero,mul_comm (q 0 0),mul_comm (q 1 1)] using o
  · intro r s
    exact ⟨_,S.add_mem (sc _ mt r) (sc _ mw s),by simp [w0,t0],by simp [w1,t1]⟩

end Grid
end Direct
end Extension
end LiftingProblem.BT3.FinitePart
