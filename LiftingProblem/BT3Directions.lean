module
public import LiftingProblem.BT3StrongPair

/-! # B3. Directions, unique pairs and decompositions -/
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

structure Direction (L : Rows n → Rows n → Prop) (x y a b : Rows n) : Prop where
  first : L x y
  second : L a b
  left : x.1 = a.1
  right : y.1 = b.1
  src : x ≠ a
  dst : y ≠ b

structure Unique (L : Rows n → Rows n → Prop) (x y a b : Rows n) : Prop
    extends Direction L x y a b where
  only : ∀ c d, Direction L x y c d → c = a ∧ d = b

def Long (L : Rows n → Rows n → Prop) (x y a b : Rows n) :=
  ∃ t u, Unique L x t a u ∧ Unique L t y u b

def Short (L : Rows n → Rows n → Prop) (x y a b : Rows n) :=
  Direction L x y a b ∧ ¬ Long L x y a b

structure Rules (r L : Rows n → Rows n → Prop) : Prop where
  le : ∀ {x y}, L x y → r x y
  order : ∀ {x y a b}, L x y → L a b → x.1 = a.1 → y.1 = b.1 →
    (x.2.val < a.2.val ↔ y.2.val < b.2.val)
  factor : ∀ {x y t}, L x y → r x t → r t y →
    ∃ a b u, Direction L x y a b ∧ Unique L x t a u ∧ Unique L t y u b

theorem Direction.swap (h : Direction L x y a b) : Direction L a b x y :=
  ⟨h.second,h.first,h.left.symm,h.right.symm,h.src.symm,h.dst.symm⟩

theorem Rules.eq (h : Rules r L) (a : L x y) (b : L c d) (u : x.1 = c.1) (v : y.1 = d.1) :
    x = c ↔ y = d := by
  have p := h.order a b u v
  have q := h.order b a u.symm v.symm
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := y
  obtain ⟨m,o⟩ := c
  obtain ⟨s,t⟩ := d
  change i = m at u
  change k = s at v
  subst m s
  simp only [Sigma.mk.injEq,heq_eq_eq,true_and] at *
  omega

theorem Unique.swap (h : Unique L x y a b) (k : Rules r L) : Unique L a b x y := by
  refine ⟨h.toDirection.swap,fun c d u ↦ ?_⟩
  have p := h.left.trans u.left
  have q := h.right.trans u.right
  by_cases e : x = c
  · exact ⟨e.symm,((k.eq h.first u.second p q).mp e).symm⟩
  have v := h.only c d ⟨h.first,u.second,p,q,e,mt (k.eq h.first u.second p q).mpr e⟩
  exact (u.src v.1.symm).elim

theorem Long.swap (h : Long L x y a b) (k : Rules r L) : Long L a b x y :=
  let ⟨t,u,p,q⟩ := h
  ⟨u,t,p.swap k,q.swap k⟩

theorem Unique.cover (h : Unique L x y a b) (k : Rules r L) (s : ¬ Long L x y a b) :
    ¬ ∃ t, r x t ∧ r t y := by
  rintro ⟨t,p,q⟩
  obtain ⟨c,d,u,f,l,m⟩ := k.factor h.first p q
  obtain ⟨rfl,rfl⟩ := h.only _ _ f
  exact s ⟨_,_,l,m⟩

inductive Chain (L : Rows n → Rows n → Prop) : Rows n → Rows n → Rows n → Rows n → Prop
  | one {x y a b : Rows n} (p : Unique L x y a b) (s : ¬ Long L x y a b) : Chain L x y a b
  | join {x y a b t u : Rows n} (p : Chain L x t a u) (q : Chain L t y u b) : Chain L x y a b

theorem Chain.first (h : Chain L x y a b) :
    ∃ t u, Unique L x t a u ∧ ¬ Long L x t a u ∧ (t = y ∧ u = b ∨ Chain L t y u b) := by
  induction h with
  | one p s => exact ⟨_,_,p,s,.inl ⟨rfl,rfl⟩⟩
  | join _ q ih _ =>
    obtain ⟨t,u,p,s,e⟩ := ih
    refine ⟨_,_,p,s,.inr ?_⟩
    rcases e with ⟨rfl,rfl⟩|w
    · exact q
    exact .join w q

variable [Fintype ι] [IsStrictOrder _ r]

theorem Rules.decompose (h : Rules r L) (v : Unique L x y a b) : Chain L x y a b := by
  classical
  let I (x y : Rows n) := Finset.univ.filter (fun z ↦ r x z ∧ r z y)
  suffices ∀ m : ℕ, ∀ x y a b, (I x y).card < m → Unique L x y a b → Chain L x y a b from
    this _ _ _ _ _ (Nat.lt_succ_self _) v
  intro m
  induction m with
  | zero => intro x y a b e; omega
  | succ m ih =>
    intro x y a b e k
    by_cases p : Long L x y a b
    swap
    · exact .one k p
    obtain ⟨t,u,l,j⟩ := p
    have f := h.le l.first
    have g := h.le j.first
    have w : t ∈ I x y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,f,g⟩
    have c : I x t ⊂ I x y := by
      refine ⟨fun z q ↦ ?_,fun d ↦ irrefl t (Finset.mem_filter.mp (d w)).2.2⟩
      obtain ⟨n,p,q⟩ := Finset.mem_filter.mp q
      exact Finset.mem_filter.mpr ⟨n,p,_root_.trans q g⟩
    have d : I t y ⊂ I x y := by
      refine ⟨fun z q ↦ ?_,fun d ↦ irrefl t (Finset.mem_filter.mp (d w)).2.1⟩
      obtain ⟨n,p,q⟩ := Finset.mem_filter.mp q
      exact Finset.mem_filter.mpr ⟨n,_root_.trans f p,q⟩
    exact .join (ih _ _ _ _ (lt_of_lt_of_le (Finset.card_lt_card c) (Nat.le_of_lt_succ e)) l)
      (ih _ _ _ _ (lt_of_lt_of_le (Finset.card_lt_card d) (Nat.le_of_lt_succ e)) j)

theorem Long.chain (p : Long L x y a b) (h : Rules r L) : Chain L x y a b :=
  let ⟨_,_,l,j⟩ := p
  .join (h.decompose l) (h.decompose j)

end Direct.Binomial
end Extension
end LiftingProblem.BT3.FinitePart
