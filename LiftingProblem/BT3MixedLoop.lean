module
public import LiftingProblem.BT3MixedPath

/-! # B2. The constraint at a loop returning to the same stage -/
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

def Restriction (S : Set (Rows n)) (Q : Submodule D (Vectors D n 2)) :=
  ∀ x : Vectors D n 2, (∀ i ∈ S, x i = 0) → x ∈ Q

def Sends (R : Rows n → Rows n → Square D 2) (S : Set (Rows n))
    (P Q : Submodule D (Vectors D n 2)) :=
  ∀ x ∈ P, (∀ i, i ∉ S → x i = 0) → applyBlocks R x ∈ Q

theorem Test.joint (t : Test D r) (l : Links r E) {S T : Set (Rows n)}
    (dis : Disjoint S T) (u : ∀ i ∈ S, Avoid E i) (v : ∀ i ∈ T, Avoid E i)
    (P Q : ℕ → Submodule D (Vectors D n 2))
    (a : ∀ p, Restriction S (P p)) (b : ∀ p, Restriction T (Q p)) :
    ∃ p q, p ≠ q ∧ ∃ (g : ι → (Square D 2)ˣ) (R : Rows n → Rows n → Square D 2),
      (∀ e ∈ E, g e.1.1 = g e.2.1) ∧ (∀ i, R i i = (g i.1).val) ∧
      (∀ i j, i ≠ j → ¬ r j i → R i j = 0) ∧
      Sends R S (P p) (P q) ∧ Sends R T (Q p) (Q q) := by
  obtain ⟨p,q,n,g,R,e,d,z,f⟩ := t.links l (fun i ↦ P i ⊓ Q i)
    (fun i x h ↦ ⟨a i x (fun j m ↦ h j (u j m)),b i x (fun j m ↦ h j (v j m))⟩)
  have w := Set.disjoint_left.mp dis
  exact ⟨p,q,n,g,R,e,d,z,fun x m o ↦ (f x ⟨m,b p x (fun j h ↦ o j (fun k ↦ w k h))⟩
    (fun j h ↦ o j (fun k ↦ h (u j k)))).1,
    fun x m o ↦ (f x ⟨a p x (fun j h ↦ o j (w h)),m⟩
    (fun j h ↦ o j (fun k ↦ h (v j k)))).2⟩

structure LoopAt (r : Rows n → Rows n → Prop) (E : Set (Rows n × Rows n))
    (x a b : Rows n) : Prop where
  first : Apart r x a
  last : Apart r x b
  diff : a ≠ b
  direction : ¬ r b a
  tie : Tied.{u} E a.1 b.1
  spare : ∀ i ∈ ({x,a,b} : Set (Rows n)), Avoid E i

def loopSpace (x a b : Rows n) (t : D) : Submodule D (Vectors D n 2) where
  carrier := {z | z x 0 = t * z a 0 ∧ z x 1 = z b 0 ∧ z a 1 = 0 ∧ z b 1 = 0}
  zero_mem' := ⟨(mul_zero _).symm,rfl,rfl,rfl⟩
  add_mem' := by
    rintro x y ⟨u,v,w,z⟩ ⟨i,j,k,l⟩
    simp only [Set.mem_ofPred_eq,Pi.add_apply,u,v,w,z,i,j,k,l,mul_add,add_zero,and_self]
  smul_mem' := by
    rintro s x ⟨u,v,w,z⟩
    simp only [Set.mem_ofPred_eq,Pi.smul_apply,smul_eq_mul,u,v,w,z,mul_zero,mul_left_comm s t,and_self]

variable {x a b : Rows n} {g : ι → (Square D 2)ˣ} {R : Rows n → Rows n → Square D 2}

omit [Fintype ι] in
theorem loop_restrict (t : D) : Restriction {x,a,b} (loopSpace x a b t) := by
  intro y o
  simp [loopSpace,o x (by simp),o a (by simp),o b (by simp)]

theorem LoopAt.force (h : LoopAt.{u} r E x a b)
    (eq : ∀ e ∈ E, g e.1.1 = g e.2.1) (d : ∀ i, R i i = (g i.1).val)
    (z : ∀ i j, i ≠ j → ¬ r j i → R i j = 0) {s t : D}
    (f : Sends R {x,a,b} (loopSpace x a b s) (loopSpace x a b t)) :
    (g x.1).val 0 1 = 0 ∧ (g x.1).val 0 0 * s = (g x.1).val 1 1 * t := by
  classical
  obtain ⟨xa,px,pa⟩ := h.first
  obtain ⟨xb,qx,qb⟩ := h.last
  have ab := h.diff
  let y : Vectors D n 2 := Pi.single x ![0,1] + Pi.single b ![1,0]
  let w : Vectors D n 2 := Pi.single x ![s,0] + Pi.single a ![1,0]
  have m := f y (by simp [y,loopSpace,xb,xa.symm,xb.symm,ab]) (by
    intro i o; simp at o; simp [y,o.1,o.2.2])
  have l := f w (by simp [w,loopSpace,xa,xa.symm,xb.symm,ab.symm]) (by
    intro i o; simp at o; simp [w,o.1,o.2.1])
  have yx (i) (u : i ≠ x) : R x i = 0 ∨ y i = 0 := by
    by_cases e : i = b
    · subst i; exact .inl (z _ _ xb qb)
    right; simp [y,u,e]
  have ya (i) (_ : i ≠ a) : R a i = 0 ∨ y i = 0 := by
    by_cases e : i = b
    · subst i; exact .inl (z _ _ ab h.direction)
    by_cases k : i = x
    · subst i; exact .inl (z _ _ xa.symm px)
    right; simp [y,e,k]
  have yb (i) (u : i ≠ b) : R b i = 0 ∨ y i = 0 := by
    by_cases k : i = x
    · subst i; exact .inl (z _ _ xb.symm qx)
    right; simp [y,u,k]
  have wx (i) (u : i ≠ x) : R x i = 0 ∨ w i = 0 := by
    by_cases e : i = a
    · subst i; exact .inl (z _ _ xa pa)
    right; simp [w,u,e]
  have wa (i) (u : i ≠ a) : R a i = 0 ∨ w i = 0 := by
    by_cases k : i = x
    · subst i; exact .inl (z _ _ xa.symm px)
    right; simp [w,u,k]
  have i := m.1
  have j := m.2.1
  have k := l.1
  rw [project _ _ _ _ yx,project _ _ _ _ ya] at i
  rw [project _ _ _ _ yx,project _ _ _ _ yb] at j
  rw [project _ _ _ _ wx,project _ _ _ _ wa] at k
  simp [y,w,Fin.sum_univ_two,d,xa,xa.symm,xb,xb.symm,ab] at i j k
  exact ⟨i,by rw [k,j,h.tie g eq,mul_comm]⟩

end Direct.Mixed
end Extension
end LiftingProblem.BT3.FinitePart
