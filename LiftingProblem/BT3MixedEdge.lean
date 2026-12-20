module
public import LiftingProblem.BT3MixedTest

/-! # B2. Identity graphs on disjoint incomparable pairs -/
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

namespace Direct.Mixed
variable {D : Type u} [Field D] {ι : Type} [Fintype ι] {n : ι → ℕ} {v : ℕ}
    {r : Rows n → Rows n → Prop} {E : Set (Rows n × Rows n)}

def Apart (r : Rows n → Rows n → Prop) (a b : Rows n) :=
  a ≠ b ∧ ¬ r a b ∧ ¬ r b a

def Avoid (E : Set (Rows n × Rows n)) (a : Rows n) :=
  ∀ e ∈ E, a ≠ e.1 ∧ a ≠ e.2

structure Links (r : Rows n → Rows n → Prop) (E : Set (Rows n × Rows n)) : Prop where
  apart : ∀ e ∈ E, Apart r e.1 e.2
  disjoint : ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
    (e.1 ≠ f.1 ∧ e.1 ≠ f.2) ∧ (e.2 ≠ f.1 ∧ e.2 ≠ f.2)

def Tied (E : Set (Rows n × Rows n)) (a b : ι) :=
  ∀ {T : Type u} (g : ι → T), (∀ e ∈ E, g e.1.1 = g e.2.1) → g a = g b

def graphSpace (E : Set (Rows n × Rows n)) (Q : Submodule D (Vectors D n v)) :
    Submodule D (Vectors D n v) where
  carrier := {x | x ∈ Q ∧ ∀ e ∈ E, x e.1 = x e.2}
  zero_mem' := ⟨Q.zero_mem,fun _ _ ↦ rfl⟩
  add_mem' := fun {x y} a b ↦ ⟨Q.add_mem a.1 b.1,fun e h ↦ by
    rw [Pi.add_apply,Pi.add_apply,a.2 e h,b.2 e h]⟩
  smul_mem' := fun z x a ↦ ⟨Q.smul_mem z a.1,fun e h ↦ by
    rw [Pi.smul_apply,Pi.smul_apply,a.2 e h]⟩

theorem project (R : Rows n → Rows n → Square D v) (x : Vectors D n v)
    (a : Rows n) (i : Fin v) (h : ∀ j, j ≠ a → R a j = 0 ∨ x j = 0) :
    applyBlocks R x a i = ∑ b, R a a i b * x a b := by
  refine Finset.sum_eq_single a ?_ (by simp)
  intro j _ u
  rcases h j u with z|z <;> simp [z]

theorem Test.links (t : Test D r) (l : Links r E) (Q : ℕ → Submodule D (Vectors D n v))
    (free : ∀ p x, (∀ a, Avoid E a → x a = 0) → x ∈ Q p) :
    ∃ p q, p ≠ q ∧ ∃ (g : ι → (Square D v)ˣ) (R : Rows n → Rows n → Square D v),
      (∀ e ∈ E, g e.1.1 = g e.2.1) ∧ (∀ i, R i i = (g i.1).val) ∧
      (∀ i j, i ≠ j → ¬ r j i → R i j = 0) ∧
      ∀ x ∈ Q p, (∀ a, ¬ Avoid E a → x a = 0) → applyBlocks R x ∈ Q q := by
  classical
  obtain ⟨p,q,h,g,R,d,z,f⟩ := t v (fun u ↦ graphSpace E (Q u))
  refine ⟨p,q,h,g,R,?_,d,z,?_⟩
  · intro e a
    obtain ⟨u,w,b⟩ := l.apart e a
    apply Units.ext
    ext i j
    let x : Vectors D n v := fun y ↦ if y = e.1 ∨ y = e.2 then Pi.single j 1 else 0
    have m : x ∈ graphSpace E (Q p) := by
      refine ⟨free p x (fun y n ↦ by simp [x,(n e a).1,(n e a).2]),?_⟩
      intro s o
      by_cases k : s = e
      · subst s; simp [x]
      obtain ⟨⟨g₁,g₂⟩,g₃,g₄⟩ := l.disjoint s o e a k
      simp [x,g₁,g₂,g₃,g₄]
    have equal := congrFun ((f x m).2 e a) i
    have left (y) (n : y ≠ e.1) : R e.1 y = 0 ∨ x y = 0 := by
      by_cases c : y = e.2
      · subst y; exact Or.inl (z _ _ u b)
      right; simp [x,n,c]
    have right (y) (n : y ≠ e.2) : R e.2 y = 0 ∨ x y = 0 := by
      by_cases c : y = e.1
      · subst y; exact Or.inl (z _ _ u.symm w)
      right; simp [x,n,c]
    rw [project R x _ i left,project R x _ i right,d,d] at equal
    simpa [x,Pi.single_apply] using equal
  intro x m o
  refine (f x ⟨m,fun e u ↦ ?_⟩).1
  rw [o _ (fun n ↦ (n e u).1 rfl),o _ (fun n ↦ (n e u).2 rfl)]

end Direct.Mixed
end Extension
end LiftingProblem.BT3.FinitePart
