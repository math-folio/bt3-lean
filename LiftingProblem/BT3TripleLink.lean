module
public import LiftingProblem.BT3ThreeLong

/-! # B3. Three linked positions exhaust a pair of types -/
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

variable {z w : Rows n}

structure Triple (L : Rows n → Rows n → Prop) (x y a b c d : Rows n) : Prop where
  p : Direction L x y a b
  q : Direction L x y c d
  s : Direction L a b c d

theorem Triple.flip (h : Triple L x y a b c d) : Triple L a b x y c d :=
  ⟨h.p.swap,h.s,h.q⟩

theorem Triple.turn (h : Triple L x y a b c d) : Triple L x y c d a b :=
  ⟨h.q,h.p,h.s.swap⟩

theorem Triple.not_unique (h : Triple L x y a b c d) : ¬ Unique L x y a b :=
  fun t ↦ h.s.src (t.only _ _ h.q).1.symm

theorem Rules.triple (k : Rules r L) (h : Direction L x y a b)
    (e : Direction L x y c d) (q : a ≠ c) : Triple L x y a b c d := by
  have u := h.left.symm.trans e.left
  have v := h.right.symm.trans e.right
  exact ⟨h,e,h.second,e.second,u,v,q,mt (k.eq h.second e.second u v).mpr q⟩

theorem Rules.extend (k : Rules r L) (h : Direction L x y a b) (e : ¬ Unique L x y a b) :
    ∃ c d, Triple L x y a b c d := by
  by_contra! n
  apply e
  refine ⟨h,fun c d v ↦ ?_⟩
  have u : a = c := by by_contra t; exact n c d (k.triple h v t)
  exact ⟨u.symm,(k.eq v.second h.second (v.left.symm.trans h.left)
    (v.right.symm.trans h.right)).mp u.symm⟩

def Small (n : ι → ℕ) := ∀ i, n i ≤ 3

theorem three_rows (h : Small n) (l : x.1 = a.1) (q : x.1 = c.1)
    (u : x ≠ a) (v : x ≠ c) (w : a ≠ c) : n x.1 = 3 ∧
    ∀ z : Rows n, x.1 = z.1 → z = x ∨ z = a ∨ z = c := by
  obtain ⟨i,j⟩ := x
  obtain ⟨i',j'⟩ := a
  obtain ⟨i'',j''⟩ := c
  change i = i' at l
  change i = i'' at q
  subst i' i''
  have n := h i
  simp only [ne_eq,Sigma.mk.injEq,heq_eq_eq,true_and] at u v w
  refine ⟨by dsimp; omega,?_⟩
  rintro ⟨s,t⟩ e
  change i = s at e
  subst s
  simp only [Sigma.mk.injEq,heq_eq_eq,true_and]
  omega

theorem Triple.sizes (h : Triple L x y a b c d) (s : Small n) :
    n x.1 = 3 ∧ n y.1 = 3 :=
  ⟨(three_rows s h.p.left h.q.left h.p.src h.q.src h.s.src).1,
    (three_rows s h.p.right h.q.right h.p.dst h.q.dst h.s.dst).1⟩

theorem Triple.all (h : Triple L x y a b c d) (s : Small n) (k : Rules r L)
    (p : L z w) (e : x.1 = z.1) (f : y.1 = w.1) :
    (z = x ∧ w = y) ∨ (z = a ∧ w = b) ∨ (z = c ∧ w = d) := by
  rcases (three_rows s h.p.left h.q.left h.p.src h.q.src h.s.src).2 z e with u|u|u
  · exact .inl ⟨u,(k.eq p h.p.first e.symm f.symm).mp u⟩
  · exact .inr (.inl ⟨u,(k.eq p h.p.second (e.symm.trans h.p.left) (f.symm.trans h.p.right)).mp u⟩)
  exact .inr (.inr ⟨u,(k.eq p h.q.second (e.symm.trans h.q.left) (f.symm.trans h.q.right)).mp u⟩)

theorem Triple.different (h : Triple L x y a b c d) (s : Small n) (k : Rules r L)
    (i : Internal r) : x.1 ≠ y.1 := by
  intro e
  have l := (i x y e).mp (k.le h.p.first)
  have m := (i a b (h.p.left.symm.trans (e.trans h.p.right))).mp (k.le h.p.second)
  have o := (i c d (h.q.left.symm.trans (e.trans h.q.right))).mp (k.le h.q.second)
  have f := h.p.left
  have g := h.q.left
  have w := s b.1
  have j := s d.1
  have u : x.2.val ≠ a.2.val := by
    rintro p; exact h.p.src (Sigma.ext f (Fin.heq_ext_iff (congrArg n f) |>.mpr p))
  have v : x.2.val ≠ c.2.val := by
    rintro p; exact h.q.src (Sigma.ext g (Fin.heq_ext_iff (congrArg n g) |>.mpr p))
  have t : a.2.val ≠ c.2.val := by
    rintro p; exact h.s.src (Sigma.ext h.s.left (Fin.heq_ext_iff (congrArg n h.s.left) |>.mpr p))
  have y₁ := s y.1
  omega

end Direct.Binomial
end Extension
end LiftingProblem.BT3.FinitePart
