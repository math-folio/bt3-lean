module
public import LiftingProblem.BT3MixedLoop

/-! # B2. Two loops, or a loop paired with two free stages -/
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

variable {x a b y c d : Rows n}

theorem unequal {g : (Square D 2)ˣ} (u : g.val 0 1 = 0) (e : g.val 0 0 = g.val 1 1)
    {s t : D} (w : g.val 0 0 * s = g.val 1 1 * t) : s = t := by
  have z : g.val 0 0 ≠ 0 := by
    intro n
    have v := congrArg (fun m : Square D 2 ↦ m 0 0) g.val_inv
    simp [Matrix.mul_apply,Fin.sum_univ_two,n,u] at v
  rw [← e] at w
  exact mul_left_cancel₀ z w

theorem Test.two_loops [Infinite D] (t : Test D r) (l : Links r E)
    (h : LoopAt.{u} r E x a b) (k : LoopAt.{u} r E y c d)
    (dis : Disjoint ({x,a,b} : Set (Rows n)) {y,c,d}) (p : Tied.{u} E x.1 y.1) : False := by
  let v := Infinite.natEmbedding D
  obtain ⟨i,j,n,g,R,e,m,z,f,w⟩ := t.joint l dis h.spare k.spare
    (fun i ↦ loopSpace x a b (v i)) (fun _ ↦ loopSpace y c d 1)
    (fun _ ↦ loop_restrict _) (fun _ ↦ loop_restrict _)
  obtain ⟨u,s⟩ := h.force e m z f
  have q := (k.force e m z w).2
  rw [mul_one,mul_one,← p g e] at q
  exact n (v.injective (unequal u q s))

def twoLines (c d : Rows n) (D : Type u) [Field D] : Submodule D (Vectors D n 2) where
  carrier := {z | z c 1 = 0 ∧ z d 1 = z d 0}
  zero_mem' := ⟨rfl,rfl⟩
  add_mem' := by
    rintro x y ⟨u,v⟩ ⟨i,j⟩
    simp only [Set.mem_ofPred_eq,Pi.add_apply,u,v,i,j,add_zero,and_self]
  smul_mem' := by
    rintro s x ⟨u,v⟩
    simp only [Set.mem_ofPred_eq,Pi.smul_apply,smul_eq_mul,u,v,mul_zero,and_self]

theorem Test.loop_lines [Infinite D] (t : Test D r) (l : Links r E)
    (h : LoopAt.{u} r E x a b) (k : ∀ i ∈ ({c,d} : Set (Rows n)), Avoid E i)
    (dis : Disjoint ({x,a,b} : Set (Rows n)) {c,d}) (cd : c ≠ d)
    (p : Tied.{u} E x.1 c.1) (q : Tied.{u} E x.1 d.1) : False := by
  classical
  let v := Infinite.natEmbedding D
  obtain ⟨i,j,n,g,R,e,m,z,f,w⟩ := t.joint l dis h.spare k
    (fun i ↦ loopSpace x a b (v i)) (fun _ ↦ twoLines c d D)
    (fun _ ↦ loop_restrict _) (by
      intro _ x u
      simp [twoLines,u c (by simp),u d (by simp)])
  obtain ⟨u,s⟩ := h.force e m z f
  have one (a : Rows _) (v : Fin 2 → D) (i : Fin 2) :
      applyBlocks R (Pi.single a v) a i = (g a.1).val i 0 * v 0 + (g a.1).val i 1 * v 1 := by
    rw [project _ _ _ _ (fun j b ↦ Or.inr (Pi.single_eq_of_ne b _)),m,Fin.sum_univ_two,
      Pi.single_eq_same]
  have r := (w (Pi.single c ![1,0]) (by simp [twoLines,cd.symm])
    (by intro a t; simp at t; simp [t.1])).1
  have b := (w (Pi.single d ![1,1]) (by simp [twoLines,cd])
    (by intro a t; simp at t; simp [t.2])).2
  rw [one,← p g e] at r
  simp at r
  rw [one,one,← q g e] at b
  simp [r,u] at b
  exact n (v.injective (unequal u b.symm s))

end Direct.Mixed
end Extension
end LiftingProblem.BT3.FinitePart
