module
public import LiftingProblem.BT3BoxRules

/-! # B3. Three decomposable directions would give a closed walk -/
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

namespace Direct.Binomial
variable {ι : Type} {n : ι → ℕ} {r L : Rows n → Rows n → Prop}
  {x y a b c d t u : Rows n}

open Mixed

def Internal (r : Rows n → Rows n → Prop) :=
  ∀ x y : Rows n, x.1 = y.1 → (r x y ↔ x.2.val < y.2.val)

theorem Internal.compare (w : Internal r) (e : x.1 = y.1) (u : x ≠ y) :
    r x y ∨ r y x := by
  rw [w x y e,w y x e.symm]
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := y
  change i = k at e
  subst k
  simp only [ne_eq,Sigma.mk.injEq,heq_eq_eq,true_and] at u
  change j.val < l.val ∨ l.val < j.val
  omega

theorem Internal.diff (w : Internal r) (p : Apart r x y) : x.1 ≠ y.1 :=
  fun h ↦ (w.compare h p.1).elim p.2.1 p.2.2

structure Initial (L : Rows n → Rows n → Prop) (x y a b : Rows n) : Prop
    extends Unique L x y a b where
  short : ¬ Long L x y a b

theorem Initial.swap (h : Initial L x y a b) (k : Rules r L) : Initial L a b x y :=
  ⟨h.toUnique.swap k,fun p ↦ h.short (p.swap k)⟩

theorem Initial.apart (h : Initial L x y a b) (g : Initial L x t c d)
    (k : Rules r L) (e : a ≠ c) : Apart r y t := by
  refine ⟨?_,fun u ↦ g.cover k g.short ⟨y,k.le h.first,u⟩,
    fun u ↦ h.cover k h.short ⟨t,k.le g.first,u⟩⟩
  rintro rfl
  exact e (h.only _ _ g.toDirection).1.symm

variable [Fintype ι] [IsStrictOrder _ r]

theorem Long.initial (p : Long L x y a b) (h : Rules r L) :
    ∃ t u, Initial L x t a u :=
  let ⟨_,_,q,s,_⟩ := (p.chain h).first
  ⟨_,_,q,s⟩

theorem Rules.three (h : Rules r L) (w : Internal r) (q : Restrictions r)
    (p : Long L x y a b) (v : Long L x y c d) (f : Long L a b c d) : False := by
  obtain ⟨i,j,e⟩ := p.initial h
  obtain ⟨k,l,g⟩ := v.initial h
  obtain ⟨m,o,u⟩ := f.initial h
  have ik := e.apart g h u.src
  have lo := (g.swap h).apart (u.swap h) h e.src
  have mj := u.apart (e.swap h) h g.src.symm
  have s := Walk.cons ik (w.diff ik) g.right g.dst
    (Walk.cons lo (w.diff lo) u.right.symm u.dst.symm (Walk.edge mj (w.diff mj)))
  exact q.closed s e.right e.dst

end Direct.Binomial
end Extension
end LiftingProblem.BT3.FinitePart
