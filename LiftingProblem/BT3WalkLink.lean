module
public import LiftingProblem.BT3MixedStep

/-! # B2. Joining disjoint sets of links -/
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

def Inside (V : Set ι) (E : Set (Rows n × Rows n)) :=
  ∀ e ∈ E, e.1.1 ∈ V ∧ e.2.1 ∈ V

theorem Avoid.join (a : Avoid E x) (b : Avoid F x) : Avoid (E ∪ F) x :=
  fun e h ↦ h.elim (a e) (b e)

theorem Avoid.add (a : Avoid E x) (b : x ≠ y) (c : x ≠ d) : Avoid (Insert.insert (y,d) E) x := by
  rintro e (rfl|m)
  · exact ⟨b,c⟩
  exact a e m

theorem Inside.away (a : Inside V E) (b : x.1 ∉ V) : Avoid E x :=
  fun e h ↦ ⟨fun t ↦ b (t.symm ▸ (a e h).1),fun t ↦ b (t.symm ▸ (a e h).2)⟩

theorem Inside.mono (a : Inside V E) (b : V ⊆ W) : Inside W E :=
  fun e h ↦ ⟨b (a e h).1,b (a e h).2⟩

theorem Inside.add (a : Inside V E) (b : x.1 ∈ V) (c : y.1 ∈ V) :
    Inside V (Insert.insert (x,y) E) := by
  rintro e (rfl|m)
  · exact ⟨b,c⟩
  exact a e m

theorem Tied.refl (E : Set (Rows n × Rows n)) (i : ι) : Tied.{u} E i i := fun _ _ ↦ rfl

variable {i j k₀ : ι}

theorem Tied.flip (a : Tied.{u} E i j) : Tied.{u} E j i := fun g h ↦ (a g h).symm
theorem Tied.chain (a : Tied.{u} E i j) (b : Tied.{u} E j k₀) : Tied.{u} E i k₀ :=
  fun g h ↦ (a g h).trans (b g h)
theorem Tied.extend (a : Tied.{u} E i j) (s : E ⊆ F) : Tied.{u} F i j :=
  fun g h ↦ a g (fun e m ↦ h e (s m))

theorem Links.add (l : Links r E) (o : Apart r x y) (p : Avoid E x) (q : Avoid E y) :
    Links r (Insert.insert (x,y) E) where
  apart := by rintro e (rfl|m); exact o; exact l.apart _ m
  disjoint := by
    rintro e (rfl|m) f (rfl|k) ne
    · exact (ne rfl).elim
    · exact ⟨p f k,q f k⟩
    · exact ⟨⟨(p e m).1.symm,(q e m).1.symm⟩,(p e m).2.symm,(q e m).2.symm⟩
    exact l.disjoint _ m _ k ne

theorem Links.join (l : Links r E) (o : Links r F)
    (p : ∀ e ∈ E, Avoid F e.1 ∧ Avoid F e.2) : Links r (E ∪ F) where
  apart := fun e m ↦ m.elim (l.apart e) (o.apart e)
  disjoint := by
    rintro e (a|a) f (b|b) ne
    · exact l.disjoint _ a _ b ne
    · exact ⟨(p e a).1 _ b,(p e a).2 _ b⟩
    · have h := (p f b).1 e a
      have w := (p f b).2 e a
      exact ⟨⟨h.1.symm,w.1.symm⟩,h.2.symm,w.2.symm⟩
    exact o.disjoint _ a _ b ne

def Wire (r : Rows n → Rows n → Prop) (V : Set ι) (x y : Rows n) :=
  ∃ E, Links r E ∧ Inside V E ∧ Avoid E x ∧ Avoid E y ∧ Tied.{u} E x.1 y.1

theorem Wire.flip (h : Wire.{u} r V x y) : Wire.{u} r V y x :=
  let ⟨e,l,m,p,q,t⟩ := h
  ⟨e,l,m,q,p,t.flip⟩

theorem Wire.empty (e : x.1 = y.1) : Wire.{u} r V x y :=
  ⟨∅,⟨by simp,by simp⟩,by simp [Inside],by simp [Avoid],by simp [Avoid],fun g _ ↦ congrArg g e⟩

end Direct.Mixed
end Extension
end LiftingProblem.BT3.FinitePart
