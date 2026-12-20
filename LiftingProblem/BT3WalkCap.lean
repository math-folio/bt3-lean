module
public import LiftingProblem.BT3WalkRoute

/-! # B2. Combining tests at ends of a chain -/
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
variable {D : Type u} [Field D] {ι : Type} {n : ι → ℕ} {v : ℕ}
    {r : Rows n → Rows n → Prop} {E : Set (Rows n × Rows n)}

variable {x y a b c d : Rows n} {V W : Set ι} {F : Set (Rows n × Rows n)}

variable {S T : Set (Rows n)} {i j : ι}

inductive Cap (r : Rows n → Rows n → Prop) (E : Set (Rows n × Rows n)) (i : ι) :
    Set (Rows n) → Prop
  | pair (a b : Rows n) (h : a ≠ b) (p : Tied.{u} E i a.1) (q : Tied.{u} E i b.1) :
      Cap r E i {a,b}
  | loop (x a b : Rows n) (h : LoopAt.{u} r E x a b) (p : Tied.{u} E i x.1) :
      Cap r E i {x,a,b}

theorem Cap.lift (t : Cap.{u} r E i S) (s : E ⊆ F) (u : Tied.{u} F j i)
    (v : ∀ z ∈ S, Avoid F z) : Cap.{u} r F j S := by
  cases t with
  | pair a b h p q => exact .pair a b h (u.chain (p.extend s)) (u.chain (q.extend s))
  | loop x a b h p =>
    exact .loop x a b ⟨h.first,h.last,h.diff,h.direction,Tied.extend h.tie s,v⟩ (u.chain (p.extend s))

theorem Cap.incompatible (n : Exclusions.{u} r) (l : Links r E)
    (h : Cap.{u} r E i S) (k : Cap.{u} r E i T) (dis : Disjoint S T)
    (a : ∀ z ∈ S, Avoid E z) (b : ∀ z ∈ T, Avoid E z) : False := by
  have d := Set.disjoint_left.mp dis
  cases h with
  | pair x y u p q =>
    cases k with
    | pair z w v f g =>
      exact n.path l (a x (by simp)) (a y (by simp)) (b z (by simp)) (b w (by simp)) u
        (fun e ↦ d (a := x) (by simp) (by simp [e])) (fun e ↦ d (a := x) (by simp) (by simp [e]))
        (fun e ↦ d (a := y) (by simp) (by simp [e])) (fun e ↦ d (a := y) (by simp) (by simp [e]))
        v (Tied.chain (Tied.flip p) q) (Tied.chain (Tied.flip p) f) (Tied.chain (Tied.flip p) g)
    | loop z w t e f => exact n.single l e a dis.symm u (Tied.chain (Tied.flip f) p) (Tied.chain (Tied.flip f) q)
  | loop x y z e f =>
    cases k with
    | pair w t u p q => exact n.single l e b dis u (Tied.chain (Tied.flip f) p) (Tied.chain (Tied.flip f) q)
    | loop w t v g h => exact n.loops l e g dis (Tied.chain (Tied.flip f) h)

def Allowed (V : Set ι) (x z : Rows n) := z = x ∨ z.1 ∈ V

def Ready (r : Rows n → Rows n → Prop) (V : Set ι) (x : Rows n) :=
  ∃ E S, Links r E ∧ Cap.{u} r E x.1 S ∧ (∀ z ∈ S, Avoid E z ∧ z.1 ∈ V) ∧
    ∀ e ∈ E, Allowed V x e.1 ∧ Allowed V x e.2

theorem Ready.link (l : Links r E) (h : Cap.{u} r E b.1 S)
    (o : Apart r x b) (v : b.1 ∈ V) (i : Inside V E) (a : x.1 ∉ V) (q : Avoid E b)
    (s : ∀ z ∈ S, Avoid E z ∧ z.1 ∈ V ∧ z ≠ b) : Ready.{u} r V x := by
  have f (z) (m : z ∈ S) := (s z m).1.add (Away a (s z m).2.1).symm (s z m).2.2
  refine ⟨_,S,l.add o (i.away a) q,h.lift (Set.subset_insert _ _)
    (fun g e ↦ e (x,b) (by simp)) f,fun z m ↦ ⟨f z m,(s z m).2.1⟩,?_⟩
  rintro e (rfl|m)
  · exact ⟨.inl rfl,.inr v⟩
  exact ⟨.inr (i e m).1,.inr (i e m).2⟩

theorem Ready.cons (h : Ready.{u} r V a) (o : Apart r x b)
    (e : b.1 = a.1) (f : b ≠ a) (u : a.1 ∉ V) (p : x.1 ∉ Insert.insert a.1 V) :
    Ready.{u} r (Insert.insert a.1 V) x := by
  obtain ⟨E,S,l,t,s,k⟩ := h
  have w (z) (g : Allowed V a z) : z.1 ∈ Insert.insert a.1 V ∧ b ≠ z := by
    rcases g with rfl|m
    · exact ⟨by simp,f⟩
    exact ⟨Set.mem_insert_of_mem _ m,Away (e.symm ▸ u) m⟩
  rw [← e] at t
  exact Ready.link l t o (by simp [e]) (fun z m ↦ ⟨(w _ (k z m).1).1,(w _ (k z m).2).1⟩) p
    (fun z m ↦ ⟨(w _ (k z m).1).2,(w _ (k z m).2).2⟩)
    (fun z m ↦ ⟨(s _ m).1,Set.mem_insert_of_mem _ (s _ m).2,(Away (e.symm ▸ u) (s _ m).2).symm⟩)

end Direct.Mixed
end Extension
end LiftingProblem.BT3.FinitePart
