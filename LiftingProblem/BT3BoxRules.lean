module
public import LiftingProblem.BT3Directions

/-! # B3. Recovering the factorization rules from matrix products -/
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

open Grid
variable {D : Type u} [Field D] [Algebra k D]
    (S : ∀ i j : ι, Submodule k (Matrix (Fin (n j)) (Fin (n i)) D))

def linked (x y : Rows n) := Bound (S x.1 y.1) y.2 x.2

def occurs (x y : Rows n) := Live (S x.1 y.1) y.2 x.2

theorem linked_order (reg : ∀ i j, Regular (S i j)) (p : linked S x y) (q : linked S a b)
    (l : x.1 = a.1) (u : y.1 = b.1) : x.2.val < a.2.val ↔ y.2.val < b.2.val := by
  obtain ⟨i,j⟩ := x
  obtain ⟨s,t⟩ := y
  obtain ⟨i',j'⟩ := a
  obtain ⟨s',t'⟩ := b
  change i = i' at l
  change s = s' at u
  subst i' s'
  exact ((reg i s).moves.order p q).symm

theorem unique_of_strong (reg : ∀ i j, Regular (S i j)) {i j : ι}
    {u v : Fin (n i)} {s t : Fin (n j)} (e : Strong (S i j) s u t v) :
    Unique (linked S) ⟨i,u⟩ ⟨j,s⟩ ⟨i,v⟩ ⟨j,t⟩ := by
  have w := mt ((reg i j).moves.unique e.1 e.2.1).mpr e.2.2.1
  refine ⟨⟨e.1,e.2.1,rfl,rfl,by simp [w],by simp [e.2.2.1]⟩,?_⟩
  rintro ⟨l,m⟩ ⟨a,b⟩ ⟨_,q,f,g,_,d⟩
  change i = l at f
  change j = a at g
  subst l a
  obtain ⟨rfl,rfl⟩ := e.other q (fun k ↦ d (by rw [k]))
  exact ⟨rfl,rfl⟩

theorem rules (reg : ∀ i j, Regular (S i j))
    (mul : ∀ i j l, ∀ x ∈ S i j, ∀ y ∈ S j l, y*x ∈ S i l) :
    Rules (occurs S) (linked S) := by
  refine ⟨fun h ↦ h.1,linked_order S reg,?_⟩
  rintro ⟨i,j⟩ ⟨l,b⟩ ⟨m,t⟩ p q z
  have h : Product (S i m) (S m l) (S i l) :=
    ⟨reg _ _,reg _ _,reg _ _,mul i m l⟩
  obtain ⟨r,u,v,f,g,w⟩ := h.strong (i := b) (j := j) (t := t) p q z
  have a := unique_of_strong S reg f
  have c := unique_of_strong S reg g
  exact ⟨⟨i,v⟩,⟨l,r⟩,⟨m,u⟩,⟨p,w,rfl,rfl,a.src,c.dst⟩,a,c⟩

end Direct.Binomial

namespace Direct
variable {ι : Type} {M : ι → Obj k A}
  {H : ∀ i, Family W (M i)} {mems : ∀ i, M i ∈ C}
  {ra : ResidueAction C W B U} {m : Indecomposable A U.V}
  {n : ι → ℕ} [IsSepClosed k] (w : ∀ i, Chart ra m (mems i) (H i) (n i))

def linkedStage (x y : Rows n) :=
  let _ := (test_field m).toField
  Binomial.linked (radicalBox w) x y

theorem stage_rules [Module.Finite k A] [Infinite k] (d : Distinct B H) (tor : Torsion C)
    (nf : FiberNF C W B U) : Binomial.Rules (precedes w) (linkedStage w) := by
  let _ := (test_field m).toField
  exact Binomial.rules (radicalBox w) (boxes w d tor nf)
    (fun _ _ _ _ p _ q ↦ boxes_mul w d p q)

end Direct
end Extension
end LiftingProblem.BT3.FinitePart
