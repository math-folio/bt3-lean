module
public import LiftingProblem.BT3WalkCap

/-! # B2. An end with a free exit and internal access -/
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

structure Base (r : Rows n → Rows n → Prop) (V : Set ι) (x : Rows n) : Prop where
  mem : x.1 ∈ V
  cap : ∃ E S, Links r E ∧ Inside V E ∧ Avoid E x ∧ Cap.{u} r E x.1 S ∧
    ∀ z ∈ S, Avoid E z ∧ z.1 ∈ V ∧ z ≠ x
  access : ∀ z : Rows n, z.1 ∈ V → z ≠ x → Wire.{u} r V x z

theorem Base.link (p : Base.{u} r V b) (o : Apart r x b) (a : x.1 ∉ V) : Ready.{u} r V x := by
  obtain ⟨_,_,l,i,q,h,s⟩ := p.cap
  exact Ready.link l h o p.mem i a q s

theorem Base.pair (v : x.1 = a.1) (w : x.1 = b.1) (u : x ≠ a) (l : x ≠ b) (p : a ≠ b) :
    Base.{u} r {x.1} x := by
  refine ⟨rfl,⟨∅,_,⟨by simp,by simp⟩,by simp [Inside],by simp [Avoid],
    Cap.pair a b p (fun g _ ↦ congrArg g v) (fun g _ ↦ congrArg g w),?_⟩,
      fun z h _ ↦ Wire.empty (Eq.symm h)⟩
  rintro z (rfl|rfl)
  · exact ⟨by simp [Avoid],v.symm,u.symm⟩
  exact ⟨by simp [Avoid],w.symm,l.symm⟩

theorem Route.base (h : Route.{u} r V a b) (p : Apart r y a) (q : Apart r y b)
    (e : x.1 = y.1) (u : x ≠ y) (o : y.1 ∉ V) (d : ¬ r b a) :
    Base.{u} r (Insert.insert y.1 V) x := by
  obtain ⟨E,l,i,m,n,t⟩ := h.wire
  have v : x.1 ∉ V := e.symm ▸ o
  have s : ∀ z ∈ ({y,a,b} : Set (Rows _)), Avoid E z ∧ z.1 ∈ Insert.insert y.1 V ∧ z ≠ x := by
    rintro z (rfl|rfl|rfl)
    · exact ⟨i.away o,by simp,u.symm⟩
    · exact ⟨m,Set.mem_insert_of_mem _ h.first,(Away v h.first).symm⟩
    exact ⟨n,Set.mem_insert_of_mem _ h.last,(Away v h.last).symm⟩
  refine ⟨by simp [e],⟨_,_,l,i.mono (Set.subset_insert _ _),i.away v,
    Cap.loop y a b ⟨p,q,h.ne,d,t,fun z k ↦ (s z k).1⟩ (fun g _ ↦ congrArg g e),s⟩,?_⟩
  rintro z (j|j) _
  · exact Wire.empty (e.trans j.symm)
  rcases h.access z j with ⟨k,w⟩|⟨k,w⟩
  · exact w.flip.add j o p e u h.first k
  exact w.flip.add j o q e u h.last k

theorem Route.flip (h : Route.{u} r V a b) : Route.{u} r V b a :=
  ⟨h.last,h.first,h.ne.symm,h.wire.flip,fun z m ↦ (h.access z m).symm⟩

theorem Through.base [IsStrictOrder _ r] (h : Through.{u} r V y y)
    (e : x.1 = y.1) (u : x ≠ y) (o : y.1 ∉ V) : Base.{u} r (Insert.insert y.1 V) x := by
  rcases h with ⟨_,p⟩|⟨a,b,p,k,q⟩
  · exact (p.1 rfl).elim
  by_cases d : r b a
  · exact k.flip.base q p e u o (fun z ↦ irrefl _ (_root_.trans d z))
  exact k.base p q e u o d

theorem Ready.mono (h : Ready.{u} r V x) (s : V ⊆ W) : Ready.{u} r W x := by
  obtain ⟨E,S,l,c,v,w⟩ := h
  have a (z) (o : Allowed V x z) : Allowed W x z := o.imp_right (@s _)
  exact ⟨E,S,l,c,fun z m ↦ ⟨(v z m).1,s (v z m).2⟩,fun e m ↦ ⟨a _ (w e m).1,a _ (w e m).2⟩⟩

end Direct.Mixed
end Extension
end LiftingProblem.BT3.FinitePart
