module
public import LiftingProblem.BT3TripleLink

/-! # B3. One common choice retaining every long direction -/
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

abbrev Decisions (n : ι → ℕ) := Rows n → Rows n → Rows n → Rows n → Prop

structure Selection (L : Rows n → Rows n → Prop) (J : Decisions n) : Prop where
  valid : ∀ {x y a b}, J x y a b → Direction L x y a b
  swap : ∀ {x y a b}, J x y a b → J a b x y
  unique : ∀ {x y a b}, Unique L x y a b → J x y a b
  long : ∀ {x y a b}, Direction L x y a b → Long L x y a b → J x y a b
  plane : ∀ {x y a b c d}, Triple L x y a b c d →
    (¬ J x y a b ∧ J x y c d ∧ J a b c d) ∨
    (J x y a b ∧ ¬ J x y c d ∧ J a b c d) ∨
    (J x y a b ∧ J x y c d ∧ ¬ J a b c d)

def Drop (L : Rows n → Rows n → Prop) (i j : ι) (S : Set (Rows n)) :=
  ∃ x y a b c d, Triple L x y a b c d ∧ ¬ Long L x y a b ∧
    x.1 = i ∧ y.1 = j ∧ S = {x,a}

theorem Drop.info {S : Set (Rows n)} (p : Drop L x.1 y.1 S) (k : Rules r L)
    (h : Direction L x y a b) (e : S = {x,a}) : ¬ Unique L x y a b ∧ ¬ Long L x y a b := by
  obtain ⟨s,t,u,v,c,d,q,o,i,j,f⟩ := p
  have left : s ∈ ({x,a} : Set (Rows n)) := by rw [← e,f]; simp
  have right : u ∈ ({x,a} : Set (Rows n)) := by rw [← e,f]; simp
  have l := (k.eq q.p.first h.first i j)
  have w := (k.eq q.p.second h.second (q.p.left.symm.trans (i.trans h.left))
    (q.p.right.symm.trans (j.trans h.right)))
  have z := k.eq q.p.first h.second (i.trans h.left) (j.trans h.right)
  have u₁ := k.eq q.p.second h.first (q.p.left.symm.trans i) (q.p.right.symm.trans j)
  rcases left with rfl|rfl <;> rcases right with rfl|rfl
  · exact (q.p.src rfl).elim
  · obtain rfl := l.mp rfl
    obtain rfl := w.mp rfl
    exact ⟨q.not_unique,o⟩
  · obtain rfl := z.mp rfl
    obtain rfl := u₁.mp rfl
    exact ⟨q.flip.not_unique,fun p ↦ o (p.swap k)⟩
  exact (q.p.src rfl).elim

theorem Drop.options {S : Set (Rows n)} (p : Drop L x.1 y.1 S) (k : Rules r L)
    (m : Small n) (h : Triple L x y a b c d) :
    S = {x,a} ∨ S = {x,c} ∨ S = {a,c} := by
  obtain ⟨s,t,u,v,_,_,q,_,i,j,rfl⟩ := p
  have l := h.all m k q.p.first i.symm j.symm
  have w := h.all m k q.p.second (i.symm.trans q.p.left) (j.symm.trans q.p.right)
  have e := q.p.src
  rcases l with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> rcases w with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;>
    first | contradiction | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl) |
      exact .inl (Set.pair_comm _ _) | exact .inr (.inl (Set.pair_comm _ _)) |
      exact .inr (.inr (Set.pair_comm _ _))

variable [Fintype ι] [IsStrictOrder _ r]
open Mixed

theorem Triple.drop (h : Triple L x y a b c d) (k : Rules r L) (i : Internal r)
    (w : Restrictions r) : ∃ S, Drop L x.1 y.1 S := by
  by_cases p : Long L x y a b
  swap
  · exact ⟨_,_,_,_,_,_,_,h,p,rfl,rfl,rfl⟩
  by_cases q : Long L x y c d
  swap
  · exact ⟨_,_,_,_,_,_,_,h.turn,q,rfl,rfl,rfl⟩
  exact ⟨_,_,_,_,_,_,_,h.flip.turn,k.three i w p q,h.p.left.symm,h.p.right.symm,rfl⟩

theorem Rules.select (k : Rules r L) (i : Internal r) (w : Restrictions r) (m : Small n) :
    ∃ J, Selection L J := by
  classical
  have p (x y : ι) : ∃ S, (∃ T, Drop L x y T) → Drop L x y S := by
    by_cases e : ∃ T, Drop L x y T
    · exact ⟨e.choose,fun _ ↦ e.choose_spec⟩
    exact ⟨∅,fun z ↦ (e z).elim⟩
  choose f a using p
  let J : Decisions n := fun x y z t ↦ Direction L x y z t ∧
    ¬ (Drop L x.1 y.1 (f x.1 y.1) ∧ f x.1 y.1 = {x,z})
  refine ⟨J,fun h ↦ h.1,?_,?_,?_,?_⟩
  · rintro x y z t ⟨h,u⟩
    refine ⟨h.swap,?_⟩
    rw [← h.left,← h.right,Set.pair_comm z x]
    exact u
  · intro x y z t h
    exact ⟨h.toDirection,fun u ↦ (u.1.info k h.toDirection u.2).1 h⟩
  · intro x y z t h b
    exact ⟨h,fun u ↦ (u.1.info k h u.2).2 b⟩
  intro x y z t c d h
  have b := a _ _ (h.drop k i w)
  have e₁ : ({x,z} : Set (Rows n)) ≠ {x,c} :=
    by
      intro e
      have a : z ∈ ({x,c} : Set (Rows n)) := by rw [← e]; simp
      exact a.elim h.p.src.symm h.s.src
  have e₂ : ({x,z} : Set (Rows n)) ≠ {z,c} := by
    intro e
    have a : x ∈ ({z,c} : Set (Rows n)) := by rw [← e]; simp
    exact a.elim h.p.src h.q.src
  have e₃ : ({x,c} : Set (Rows n)) ≠ {z,c} := by
    intro e
    have a : x ∈ ({z,c} : Set (Rows n)) := by rw [← e]; simp
    exact a.elim h.p.src h.q.src
  simp only [J,h.p,h.q,h.s,true_and,← h.p.left,← h.p.right,b,not_not]
  rcases b.options k m h with e|e|e
  · exact .inl ⟨e,e ▸ e₁,e ▸ e₂⟩
  · exact .inr (.inl ⟨e ▸ e₁.symm,e,e ▸ e₃⟩)
  exact .inr (.inr ⟨e ▸ e₂.symm,e ▸ e₃.symm,e⟩)

end Direct.Binomial
end Extension
end LiftingProblem.BT3.FinitePart
