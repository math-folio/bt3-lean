module
public import LiftingProblem.BT3Binomial

/-! # B3. A path through a linked position forces two linked factors -/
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

variable {q : ℕ} {N : Submodule k (Matrix (Fin q) (Fin p) D)}
  {P : Submodule k (Matrix (Fin q) (Fin n) D)}
  {i r : Fin q} {j v : Fin n} {t u s : Fin p}

structure Product (M : Submodule k (Matrix (Fin p) (Fin n) D))
    (N : Submodule k (Matrix (Fin q) (Fin p) D))
    (P : Submodule k (Matrix (Fin q) (Fin n) D)) : Prop where
  source : Regular M
  target : Regular N
  result : Regular P
  mul : ∀ x ∈ M, ∀ y ∈ N, y*x ∈ P

theorem sparse_row (h : Moves M) (a : Live M t j) :
    ∃ x ∈ M, x t j ≠ 0 ∧ ∀ s, s ≠ j → x t s = 0 := by
  by_cases e : Free M t j
  · exact ⟨_,e 1,by simp,fun r n ↦ by simp [Ne.symm n]⟩
  obtain ⟨x,m,u⟩ := a
  obtain ⟨y,l,c,b⟩ := clean m
  have q : y t j ≠ 0 := by rwa [b t j e]
  refine ⟨y,l,q,fun r n ↦ ?_⟩
  by_contra v
  exact n ((h.unique (c.bound l v) (c.bound l q)).mp rfl)

theorem Product.factors (h : Product M N P) (z : Bound P i j) (a : Live M t j) (b : Live N i t) :
    Bound M t j ∧ Bound N i t := by
  refine ⟨⟨a,fun e ↦ ?_⟩,⟨b,fun e ↦ ?_⟩⟩
  · obtain ⟨y,m,u,o⟩ := sparse h.target.moves b
    refine z.2 (h.result.scaling.isolate (h.mul _ (e 1) _ m) ?_ fun r s n ↦ Or.inl ?_)
    · simpa [Matrix.mul_apply,Matrix.single_apply] using u
    rcases n with n|n
    · by_cases e : s = j
      · subst s; simp [Matrix.mul_apply,Matrix.single_apply,o r n]
      simp [Matrix.mul_apply,Ne.symm e]
    simp [Matrix.mul_apply,Ne.symm n]
  obtain ⟨x,m,u,o⟩ := sparse_row h.source.moves a
  refine z.2 (h.result.scaling.isolate (h.mul _ m _ (e 1)) ?_ fun r s n ↦ Or.inl ?_)
  · simpa [Matrix.mul_apply,Matrix.single_apply] using u
  rcases n with n|n
  · simp [Matrix.mul_apply,Ne.symm n]
  by_cases e : r = i
  · subst r; simp [Matrix.mul_apply,Matrix.single_apply,o s n]
  simp [Matrix.mul_apply,Ne.symm e]

theorem another (h : Scaling P) (z : Bound P i j) {x} (m : x ∈ P) (n : x i j ≠ 0) :
    ∃ a b, x a b ≠ 0 ∧ Bound P a b ∧ (a ≠ i ∨ b ≠ j) := by
  by_contra! k
  refine z.2 (h.isolate m n fun a b e ↦ ?_)
  by_contra! u
  obtain ⟨rfl,rfl⟩ := k a b u.1 ⟨⟨_,m,u.1⟩,u.2⟩
  simp at e

theorem Product.matching (h : Product M N P) (z : Bound P i j)
    (a : Bound M t j) (b : Bound N i t) (c : Bound M u v) (d : Bound N r s)
    (tu : t ≠ u) (ir : i ≠ r) : u = s ∧ Bound P r v := by
  obtain ⟨x,m,x₀,_,l⟩ := h.source.two a c tu
  obtain ⟨y,n,y₀,_,g⟩ := h.target.two b d ir
  have jv := mt (h.source.moves.unique a c).mpr tu
  have ts := mt (h.target.moves.unique b d).mpr ir
  have e : (y*x) i j ≠ 0 := by
    rw [Matrix.mul_apply,Finset.sum_eq_single t]
    · exact mul_ne_zero y₀ x₀
    · intro w _ p
      have q : x w j = 0 := by
        by_contra k
        exact (l _ _ k).elim (fun o ↦ p o.1) (fun o ↦ jv o.2)
      rw [q,mul_zero]
    simp
  obtain ⟨a',b',f,w,o⟩ := another h.result.scaling z (h.mul x m y n) e
  rw [Matrix.mul_apply] at f
  obtain ⟨k,_,p⟩ := Finset.exists_ne_zero_of_sum_ne_zero f
  obtain ⟨y₁,x₁⟩ := mul_ne_zero_iff.mp p
  have j₁ := g _ _ y₁
  have j₂ := l _ _ x₁
  rcases j₁ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases j₂ with ⟨l₁,l₂⟩|⟨l₁,l₂⟩
  · exact (o.elim (· rfl) (· l₂)).elim
  · exact (tu l₁).elim
  · exact (ts l₁.symm).elim
  · exact ⟨l₁.symm,l₂ ▸ w⟩

end Grid
end Direct
end Extension
end LiftingProblem.BT3.FinitePart
