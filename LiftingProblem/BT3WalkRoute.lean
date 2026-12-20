module
public import LiftingProblem.BT3WalkLink

/-! # B2. A chain with a choice of directions from every internal vertex -/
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

theorem Away (m : x.1 ∉ V) (h : y.1 ∈ V) : x ≠ y := fun e ↦ m (e.symm ▸ h)

theorem Apart.flip (h : Apart r x y) : Apart r y x := ⟨h.1.symm,h.2.2,h.2.1⟩

theorem Wire.add (t : Wire.{u} r V a b) (m : b.1 ∈ V) (u : x.1 ∉ V) (o : Apart r x a)
    (e : y.1 = x.1) (f : y ≠ x) (g : a.1 ∈ V) (ne : b ≠ a) :
    Wire.{u} r (Insert.insert x.1 V) y b := by
  obtain ⟨E,l,i,p,q,w⟩ := t
  have z : y.1 ∉ V := e.symm ▸ u
  refine ⟨_,l.add o (i.away u) p,(i.mono (Set.subset_insert _ _)).add (by simp) (by simp [g]),
    (i.away z).add f (Away z g),q.add (Away u m).symm ne,?_⟩
  intro T v k
  rw [e,k (x,a) (by simp)]
  exact w v (fun l h ↦ k _ (Set.mem_insert_of_mem _ h))

structure Route (r : Rows n → Rows n → Prop) (V : Set ι) (a b : Rows n) : Prop where
  first : a.1 ∈ V
  last : b.1 ∈ V
  ne : a ≠ b
  wire : Wire.{u} r V a b
  access : ∀ z : Rows n, z.1 ∈ V →
    (z ≠ a ∧ Wire.{u} r V z a) ∨ (z ≠ b ∧ Wire.{u} r V z b)

theorem Route.single (e : a.1 = b.1) (v : a ≠ b) : Route.{u} r {a.1} a b := by
  refine ⟨rfl,e.symm,v,Wire.empty e,fun z h ↦ ?_⟩
  have k : z.1 = a.1 := h
  by_cases m : z = a
  · subst z; exact .inr ⟨v,Wire.empty e⟩
  exact .inl ⟨m,Wire.empty k⟩

theorem Wire.mono (h : Wire.{u} r V x y) (s : V ⊆ W) : Wire.{u} r W x y :=
  let ⟨E,l,i,p,q,t⟩ := h
  ⟨E,l,i.mono s,p,q,t⟩

theorem Route.extend (h : Route.{u} r V a b) (o : Apart r x a) (u : x.1 ∉ V)
    (e : y.1 = x.1) (f : y ≠ x) : Route.{u} r (Insert.insert x.1 V) y b := by
  have z : y.1 ∉ V := e.symm ▸ u
  have t := h.wire.add h.last u o e f h.first h.ne.symm
  refine ⟨by simp [e],Set.mem_insert_of_mem _ h.last,Away z h.last,t,?_⟩
  rintro v (i|i)
  · by_cases g : v = y
    · subst v; exact .inr ⟨Away z h.last,t⟩
    exact .inl ⟨g,Wire.empty (i.trans e.symm)⟩
  rcases h.access v i with ⟨q,w⟩|⟨q,w⟩
  · exact .inl ⟨(Away z i).symm,(w.flip.add i u o e f h.first q).flip⟩
  exact .inr ⟨q,w.mono (Set.subset_insert _ _)⟩

def Through (r : Rows n → Rows n → Prop) (V : Set ι) (x y : Rows n) :=
  (V = ∅ ∧ Apart r x y) ∨ ∃ a b, Apart r x a ∧ Route.{u} r V a b ∧ Apart r y b

theorem Through.cons (h : Through.{u} r V a y) (o : Apart r x b)
    (e : b.1 = a.1) (f : b ≠ a) (u : a.1 ∉ V) :
    Through.{u} r (Insert.insert a.1 V) x y := by
  right
  rcases h with ⟨rfl,k⟩|⟨c,d,p,q,s⟩
  · exact ⟨b,a,o,by simpa [e] using (Route.single (r := r) e f),k.flip⟩
  exact ⟨b,d,o,q.extend p u e f,s⟩

end Direct.Mixed
end Extension
end LiftingProblem.BT3.FinitePart
