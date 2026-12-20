module
public import LiftingProblem.BT3WalkBase

/-! # B2. Closing a chain at an unused stage or returning to its starting stage -/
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

def Finish (r : Rows n → Rows n → Prop) (V : Set ι) (x : Rows n) :=
  ∃ E S, Links r E ∧ Cap.{u} r E x.1 S ∧ (∀ z ∈ S, Avoid E z ∧ Allowed V x z) ∧
    ∀ e ∈ E, Allowed V x e.1 ∧ Allowed V x e.2

theorem Ready.finish (h : Ready.{u} r V x) : Finish.{u} r V x :=
  let ⟨e,s,l,c,p,q⟩ := h
  ⟨e,s,l,c,fun z m ↦ ⟨(p z m).1,.inr (p z m).2⟩,q⟩

theorem Route.finish (h : Route.{u} r V a b) (p : Apart r x a) (q : Apart r x b)
    (o : x.1 ∉ V) (d : ¬ r b a) : Finish.{u} r V x := by
  obtain ⟨E,l,i,m,n,t⟩ := h.wire
  have s : ∀ z ∈ ({x,a,b} : Set (Rows _)), Avoid E z ∧ Allowed V x z := by
    rintro z (rfl|rfl|rfl)
    · exact ⟨i.away o,.inl rfl⟩
    · exact ⟨m,.inr h.first⟩
    exact ⟨n,.inr h.last⟩
  exact ⟨_,_,l,Cap.loop x a b ⟨p,q,h.ne,d,t,fun z k ↦ (s z k).1⟩
    (Tied.refl _ _),s,fun e g ↦ ⟨.inr (i e g).1,.inr (i e g).2⟩⟩

theorem Through.finish [IsStrictOrder _ r] (h : Through.{u} r V x x) (o : x.1 ∉ V) :
    Finish.{u} r V x := by
  rcases h with ⟨_,p⟩|⟨a,b,p,k,q⟩
  · exact (p.1 rfl).elim
  by_cases d : r b a
  · exact k.flip.finish q p o (fun z ↦ irrefl _ (_root_.trans d z))
  exact k.finish p q o d

theorem Base.block (ex : Exclusions.{u} r) (h : Base.{u} r V x)
    (k : Finish.{u} r W x) (o : Disjoint V W) : False := by
  obtain ⟨E,S,l,i,p,c,s⟩ := h.cap
  obtain ⟨F,T,m,b,t,f⟩ := k
  have q (z) (g : Allowed W x z) : Avoid E z := by
    rcases g with rfl|g
    · exact p
    exact i.away (fun u ↦ Set.disjoint_left.mp o u g)
  have u (z) (w : z ∈ S) (y) (v : Allowed W x y) : z ≠ y := by
    rcases v with rfl|v
    · exact (s z w).2.2
    exact Away (fun a ↦ Set.disjoint_left.mp o (s z w).2.1 a) v
  have d (z) (w : z ∈ S) : Avoid (F ∪ E) z :=
    Avoid.join (fun e a ↦ ⟨u z w _ (f e a).1,u z w _ (f e a).2⟩) (s z w).1
  have a (z) (w : z ∈ T) := (t z w).1.join (q _ (t z w).2)
  exact Cap.incompatible ex (m.join l (fun e a ↦ ⟨q _ (f e a).1,q _ (f e a).2⟩))
    (c.lift Set.subset_union_right (Tied.refl _ _) d)
    (b.lift Set.subset_union_left (Tied.refl _ _) a)
    (Set.disjoint_left.mpr fun z e w ↦ u z e z (t z w).2 rfl) d a

theorem Through.block (ex : Exclusions.{u} r) (h : Through.{u} r V x y)
    (k : Wire.{u} r W x y) (o : Disjoint V W) (u : x.1 ∉ V) (v : y.1 ∉ V) (w : x ≠ y) : False := by
  obtain ⟨E,l,i,p,q,t⟩ := k
  rcases h with ⟨_,g⟩|⟨a,b,g,s,z⟩
  · exact ex.cycle l p q g t
  obtain ⟨F,m,j,d,e,f⟩ := s.wire
  have dis (a : Rows _) (b : a.1 ∈ V) : Avoid E a :=
    i.away (Set.disjoint_left.mp o b)
  have le := m.join l (fun k h ↦ ⟨dis _ (j k h).1,dis _ (j k h).2⟩)
  have add := le.add z ((j.away v).join q) (e.join (dis _ s.last))
  refine ex.cycle add (((j.away u).join p).add w (Away u s.last))
    ((d.join (dis _ s.first)).add (Away v s.first).symm s.ne) g ?_
  intro T h₁ h₂
  exact (t h₁ (fun k q ↦ h₂ k (Set.mem_insert_of_mem _ (.inr q)))).trans
    ((h₂ (y,b) (by simp)).trans (f h₁ (fun k q ↦ h₂ k (Set.mem_insert_of_mem _ (.inl q)))).symm)

end Direct.Mixed
end Extension
end LiftingProblem.BT3.FinitePart
