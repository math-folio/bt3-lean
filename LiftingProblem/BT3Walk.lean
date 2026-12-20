module
public import LiftingProblem.BT3WalkSearch

/-! # B2. Excluding all nonempty closed walks and walks between triples -/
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

inductive Walk (r : Rows n → Rows n → Prop) : Rows n → Rows n → Prop
  | edge {x y : Rows n} (p : Apart r x y) (h : x.1 ≠ y.1) : Walk r x y
  | cons {x a b y : Rows n} (p : Apart r x a) (h : x.1 ≠ a.1) (u : a.1 = b.1) (e : a ≠ b)
      (q : Walk r b y) : Walk r x y

theorem Walk.cover (w : Walk r x y) :
    ∃ P : Set (Rows n), x ∈ P ∧ y ∈ P ∧
      (∀ a ∈ P, ∃ b ∈ P, Apart r a b ∧ a.1 ≠ b.1) ∧
      ∀ a ∈ P, a = x ∨ a = y ∨ ∃ b ∈ P, a.1 = b.1 ∧ a ≠ b := by
  induction w with
  | @edge x y p h =>
    refine ⟨{x,y},by simp,by simp,?_,?_⟩
    · rintro a (rfl|rfl)
      · exact ⟨y,by simp,p,h⟩
      exact ⟨x,by simp,p.flip,h.symm⟩
    rintro a (rfl|rfl)
    · exact .inl rfl
    exact .inr (.inl rfl)
  | @cons x a b y p h u e q ih =>
    obtain ⟨P,m,t,l,k⟩ := ih
    let Q := Insert.insert x (Insert.insert a P)
    have i : P ⊆ Q := fun _ g ↦ .inr (.inr g)
    have j : a ∈ Q := .inr (.inl rfl)
    refine ⟨Q,.inl rfl,i t,?_,?_⟩
    · rintro z (rfl|rfl|s)
      · exact ⟨a,j,p,h⟩
      · exact ⟨x,.inl rfl,p.flip,h.symm⟩
      obtain ⟨v,n,o,f⟩ := l z s
      exact ⟨v,i n,o,f⟩
    rintro z (rfl|rfl|s)
    · exact .inl rfl
    · exact .inr (.inr ⟨b,i m,u,e⟩)
    right
    rcases k z s with rfl|rfl|⟨v,n,o,f⟩
    · exact .inr ⟨a,j,u.symm,e.symm⟩
    · exact .inl rfl
    exact .inr ⟨v,i n,o,f⟩

theorem spares (h : n x.1 = 3) : Spares x := by
  obtain ⟨i,a⟩ := x
  change n i = 3 at h
  have e : ∃ b c : Fin (n i), a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    revert a
    rw [h]
    intro a
    fin_cases a
    · exact ⟨1,2,by decide,by decide,by decide⟩
    · exact ⟨0,2,by decide,by decide,by decide⟩
    · exact ⟨0,1,by decide,by decide,by decide⟩
  obtain ⟨b,c,u,v,w⟩ := e
  exact ⟨⟨i,b⟩,⟨i,c⟩,rfl,rfl,by simp [u],by simp [v],by simp [w]⟩

variable [Fintype ι] [IsStrictOrder _ r]

theorem Exclusions.no_closed (ex : Exclusions.{u} r) (w : Walk r x y)
    (e : x.1 = y.1) (h : x ≠ y) : False := by
  obtain ⟨P,a,b,l,k⟩ := w.cover
  refine ex.no_active (P := P) ⟨l,fun z m ↦ .inr ?_⟩ a
  rcases k z m with rfl|rfl|u
  · exact ⟨y,b,e,h⟩
  · exact ⟨x,a,e.symm,h.symm⟩
  exact u

theorem Exclusions.no_triples (ex : Exclusions.{u} r) (w : Walk r x y)
    (e : n x.1 = 3) (h : n y.1 = 3) : False := by
  obtain ⟨P,a,b,l,k⟩ := w.cover
  refine ex.no_active (P := P) ⟨l,fun z m ↦ ?_⟩ a
  rcases k z m with rfl|rfl|u
  · exact .inl (spares e)
  · exact .inl (spares h)
  exact .inr u

omit [IsStrictOrder _ r] [Fintype ι] in
theorem Exclusions.h4 (ex : Exclusions.{u} r) (p : Apart r x a) (q : Apart r y b)
    (e : x.1 = y.1) (h : n x.1 = 3) (v : n a.1 = 2) (w : n b.1 = 2) : x = y := by
  by_contra xy
  obtain ⟨c,d,xc,xd,u,f,g⟩ := spares h
  have extra (z : Rows n) (m : n z.1 = 2) : ∃ k : Rows n, z.1 = k.1 ∧ z ≠ k := by
    obtain ⟨i,j⟩ := z
    change n i = 2 at m
    have a : ∃ k : Fin (n i), j ≠ k := by
      revert j
      rw [m]
      intro j
      fin_cases j
      · exact ⟨1,by decide⟩
      exact ⟨0,by decide⟩
    obtain ⟨k,t⟩ := a
    exact ⟨⟨i,k⟩,rfl,by simp [t]⟩
  obtain ⟨a',i,j⟩ := extra a v
  obtain ⟨b',k,l⟩ := extra b w
  have t : x.1 ≠ a.1 ∧ x.1 ≠ b.1 := by
    constructor <;> intro z <;> rw [z] at h <;> omega
  by_cases z : y = c
  · exact ex.fork ⟨xy,f,by rw [z]; exact g,j,l,p,q,⟨e,xd⟩,⟨i,k⟩,t⟩
  exact ex.fork ⟨xy,u,z,j,l,p,q,⟨e,xc⟩,⟨i,k⟩,t⟩

end Direct.Mixed
end Extension
end LiftingProblem.BT3.FinitePart
