module
public import LiftingProblem.BT3MixedEdge

/-! # B2. Excluding cycles whose incident stages are distinct -/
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

variable {a b : Rows n}

def graphLine (a b : Rows n) (t : D) : Submodule D (Vectors D n 1) where
  carrier := {x | x b 0 = t * x a 0}
  zero_mem' := (mul_zero _).symm
  add_mem' := fun {x y} h g ↦ by
    change x b 0 + y b 0 = t * (x a 0 + y a 0)
    rw [h,g,mul_add]
  smul_mem' := fun z x h ↦ by
    change z * x b 0 = t * (z * x a 0)
    rw [h,mul_left_comm]

theorem Test.no_cycle [Infinite D] (t : Test D r) (l : Links r E)
    (ha : Avoid E a) (hb : Avoid E b) (c : Apart r a b) (h : Tied.{u} E a.1 b.1) : False := by
  classical
  let y := Infinite.natEmbedding D
  obtain ⟨p,q,n,g,R,e,d,z,f⟩ := t.links l (fun i ↦ graphLine a b (y i)) (by
    intro p x u
    change x b 0 = y p * x a 0
    rw [u _ ha,u _ hb]; simp)
  obtain ⟨u,w,s⟩ := c
  let x : Vectors D _ 1 := fun i _ ↦ if i = a then 1 else if i = b then y p else 0
  have m : x ∈ graphLine a b (y p) := by
    change x b 0 = y p * x a 0
    simp [x,u.symm]
  have q₁ : applyBlocks R x b 0 = y q * applyBlocks R x a 0 :=
    f x m (fun i v ↦ by
      have i₁ : i ≠ a := fun g ↦ v (g.symm ▸ ha)
      have i₂ : i ≠ b := fun g ↦ v (g.symm ▸ hb)
      ext j; simp [x,i₁,i₂])
  have left (i) (n : i ≠ a) : R a i = 0 ∨ x i = 0 := by
    by_cases o : i = b
    · subst i; exact Or.inl (z _ _ u s)
    right; ext j; simp [x,n,o]
  have right (i) (n : i ≠ b) : R b i = 0 ∨ x i = 0 := by
    by_cases o : i = a
    · subst i; exact Or.inl (z _ _ u.symm w)
    right; ext j; simp [x,n,o]
  rw [project R x _ _ right,project R x _ _ left,d,d,h g e] at q₁
  have nz : (g b.1).val 0 0 ≠ 0 := fun v ↦ (g b.1).ne_zero (Matrix.ext fun i j ↦ by
    fin_cases i; fin_cases j; exact v)
  simp [x,u.symm] at q₁
  rw [mul_comm (y q)] at q₁
  exact n (y.injective (mul_left_cancel₀ nz q₁))

end Direct.Mixed
end Extension
end LiftingProblem.BT3.FinitePart
