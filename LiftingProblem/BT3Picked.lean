module
public import LiftingProblem.BT3Selection

/-! # B3. Comparing two selected short directions -/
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
variable {J : Decisions n} {z w l o : Rows n}

structure Picked (L : Rows n → Rows n → Prop) (J : Decisions n) (x y a b : Rows n) : Prop
    extends Direction L x y a b where
  chosen : J x y a b
  short : ¬ Long L x y a b

theorem Picked.swap (h : Picked L J x y a b) (k : Rules r L) (s : Selection L J) :
    Picked L J a b x y := ⟨h.toDirection.swap,s.swap h.chosen,fun p ↦ h.short (p.swap k)⟩

theorem Picked.skip (p : Picked L J x y a b) (k : Rules r L)
    (h : r x t) (i : r t y) :
    ∃ c d u, Triple L x y a b c d ∧ Unique L x t c u ∧ Unique L t y u d := by
  obtain ⟨c,d,u,q,l,g⟩ := k.factor p.first h i
  have e : a ≠ c := by
    intro o
    have v := (k.eq p.second q.second (p.left.symm.trans q.left)
      (p.right.symm.trans q.right)).mp o
    subst c d
    exact p.short ⟨_,_,l,g⟩
  exact ⟨c,d,u,k.triple p.toDirection q e,l,g⟩

theorem Triple.no_strong (h : Triple L x y a b c d) (k : Rules r L)
    (p : Unique L t u z w) (e : x.1 = t.1) (f : y.1 = u.1) : False := by
  have v (a' b') (s : L a' b') (i : x.1 = a'.1) (j : y.1 = b'.1) :
      a' = t ∨ a' = z := by
    by_cases g : t = a'
    · exact .inl g.symm
    have l := e.symm.trans i
    have q := f.symm.trans j
    exact .inr (p.only a' b' ⟨p.first,s,l,q,g,mt (k.eq p.first s l q).mpr g⟩).1
  have l := v _ _ h.p.first rfl rfl
  have g := v _ _ h.p.second h.p.left h.p.right
  have q := v _ _ h.q.second h.q.left h.q.right
  have i := h.p.src
  have j := h.q.src
  have u := h.s.src
  grind

theorem Picked.less (p : Picked L J x y a b) (q : Picked L J x t c d)
    (k : Rules r L) (e : r y t) :
    Unique L x y a b ∧ ∃ z, Triple L x t c d a z ∧ Long L x t a z ∧ Unique L y t b z := by
  obtain ⟨w,z,u,h,l,g⟩ := q.skip k (k.le p.first) e
  obtain ⟨rfl,rfl⟩ := l.only _ _ p.toDirection
  exact ⟨l,z,h,⟨_,_,l,g⟩,g⟩

theorem Picked.no_less (p : Picked L J x y a b) (q : Picked L J x t a d)
    (k : Rules r L) : ¬ r y t := by
  intro e
  obtain ⟨_,_,h,_⟩ := p.less q k e
  exact h.s.src rfl

theorem Picked.apart (p : Picked L J x y a b) (q : Picked L J x t a d)
    (k : Rules r L) (e : y.1 ≠ t.1) : Apart r y t :=
  ⟨fun u ↦ e (u ▸ rfl),p.no_less q k,q.no_less p k⟩

theorem Picked.determined (p : Picked L J x y a b) (q : Picked L J x t a d)
    (k : Rules r L) (s : Selection L J) (h : Restrictions r) :
    y = t ∧ b = d := by
  by_cases e : y.1 = t.1
  · exact ⟨(k.eq p.first q.first rfl e).mp rfl,
      (k.eq p.second q.second rfl (p.right.symm.trans (e.trans q.right))).mp rfl⟩
  have f : b.1 ≠ d.1 := fun z ↦ e (p.right.trans (z.trans q.right.symm))
  exact (h.closed (Walk.cons (p.apart q k e) e q.right q.dst
    (.edge ((q.swap k s).apart (p.swap k s) k f.symm) f.symm)) p.right p.dst).elim

end Direct.Binomial
end Extension
end LiftingProblem.BT3.FinitePart
