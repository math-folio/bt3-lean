module
public import LiftingProblem.BT3Triangle

/-! # B1. The three possible sizes of matching corners -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

namespace Subspace
variable {R D V : Type u} [Ring R] [Ring D] [Algebra k R] [Algebra k D]
  [AddCommGroup V] [Module k V]

variable {l : R →ₐ[k] Module.End k V} {d : D →ₐ[k] Module.End k V}
  {P Q : Submodule k V}
variable {T Z : Submodule k V} {i : Head R ≃ₐ[k] D}

variable [Module.Finite k D] [Module.Finite k V]
namespace Shift
variable (g : IsField D) (c : ∀ r t, Commute (l r) (d t))

omit [Module.Finite k D] [Module.Finite k V] in
theorem lift_diag (i : Head R ≃ₐ[k] D) (a : D) :
    ∃ r, i (headMap k R r) = a :=
  let ⟨r,h⟩ := Ideal.Quotient.mk_surjective (i.symm a)
  ⟨r,(congrArg i h).trans (i.apply_symm_apply a)⟩

theorem form_three (s : Shift l d i 3) (r : R) :
    s.matrix g c r = Triangle.mat (i (headMap k _ r))
      (s.matrix g c r 1 0) (s.matrix g c r 2 1) (s.matrix g c r 2 0) := by
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b <;> first | rfl | (rw [s.triangular g c r _ _ (by decide)]; rfl)

theorem has_shift (s : Shift l d i 3) : Triangle.HasShift (s.matrix g c).range where
  shift := ⟨s.r,Matrix.ext fun a b ↦ (s.shift_entry g c a b).trans
    (by fin_cases a <;> fin_cases b <;> rfl)⟩
  lifts a := by
    obtain ⟨r,h⟩ := lift_diag i a
    have u := form_three g c s r
    rw [h] at u
    exact ⟨_,_,_,r,u⟩
  only := by rintro _ ⟨r,rfl⟩; exact ⟨_,_,_,_,form_three g c s r⟩

def two (a x : D) : Square D 2 := !![a,0; x,a]

theorem form_two (s : Shift l d i 2) (r : R) :
    s.matrix g c r = two (i (headMap k _ r)) (s.matrix g c r 1 0) := by
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b <;> first | rfl | (rw [s.triangular g c r _ _ (by decide)]; rfl)

theorem all_two (s : Shift l d i 2) (a x : D) : two a x ∈ (s.matrix g c).range := by
  obtain ⟨r,h⟩ := lift_diag i a
  obtain ⟨q,m⟩ := lift_diag i (x - s.matrix g c r 1 0)
  have sh : s.matrix g c s.r = two 0 1 := Matrix.ext fun y z ↦
    (s.shift_entry g c y z).trans (by fin_cases y <;> fin_cases z <;> rfl)
  refine ⟨r + q*s.r,?_⟩
  have u := form_two g c s r
  have v := form_two g c s q
  rw [h] at u
  rw [m] at v
  change s.matrix g c (r + q*s.r) = two a x
  rw [map_add,map_mul,sh,v]
  conv_lhs => lhs; rw [u]
  apply Matrix.ext
  intro y z
  fin_cases y <;> fin_cases z <;> simp [two]

theorem all_one (s : Shift l d i 1) (a : D) :
    Matrix.of (fun _ _ ↦ a) ∈ (s.matrix g c).range := by
  obtain ⟨r,h⟩ := lift_diag i a
  refine ⟨r,Matrix.ext fun y z ↦ ?_⟩
  have e : y = z := Subsingleton.elim _ _
  subst y
  change s.matrix g c r z z = a
  rw [s.triangular g c r _ _ le_rfl,h,ite_eq_left rfl]

end Shift


def Short (l : R →ₐ[k] Module.End k V) (d : D →ₐ[k] Module.End k V)
    (g : IsField D) (c : ∀ r t, Commute (l r) (d t)) : Prop :=
  ∃ i : Head R ≃ₐ[k] D,
    (∃ s : Shift l d i 1, ∀ a, Matrix.of (fun _ _ ↦ a) ∈ (s.matrix g c).range) ∨
    (∃ s : Shift l d i 2, ∀ a x, Shift.two a x ∈ (s.matrix g c).range) ∨
    (∃ s : Shift l d i 3, Triangle.HasShift (s.matrix g c).range ∧
      Triangle.Classification (s.matrix g c).range)

variable [Module.Finite k R] [IsSepClosed k] [Nontrivial V]

theorem Limit.short (t : Limit l d) (f : IsField (Head R)) (g : IsField D)
    (c : ∀ r y, Commute (l r) (d y)) (eq : finrank k (Head R) = finrank k D) :
    Short l d g c := by
  obtain ⟨i,flag⟩ := t.flag f g c eq
  have := g.nontrivial
  have p : 0 < finrank k D := finrank_pos
  obtain ⟨b,bt,h,_⟩ := costs f g c
  have r := h.right_le.trans_lt (t _ bt)
  rw [eq,show 4*finrank k D*finrank k D = finrank k D*(4*finrank k D) by ring] at r
  have w := degree_small p finrank_pos h.right ((Nat.mul_lt_mul_left p).mp r)
  have make (n : ℕ) (u : 0 < n) (v : n ≤ 3) (dim : finrank k V = n * finrank k D) :
      Nonempty (Shift l d i n) :=
    let ⟨s⟩ := series_exists flag g (P := ⊤)
      ⟨fun _ _ _ ↦ Submodule.mem_top,fun _ _ _ ↦ Submodule.mem_top⟩ ((finrank_top _ _).trans dim)
    shift_exists s t f g c eq u v dim
  refine ⟨i,?_⟩
  rcases w with e | e | e
  · obtain ⟨s⟩ := make 1 (by decide) (by decide) (e.trans (one_mul _).symm)
    exact Or.inl ⟨s,s.all_one g c⟩
  · obtain ⟨s⟩ := make 2 (by decide) (by decide) e
    exact Or.inr (Or.inl ⟨s,s.all_two g c⟩)
  · obtain ⟨s⟩ := make 3 (by decide) (by decide) e
    exact Or.inr (Or.inr ⟨s,s.has_shift g c,Triangle.classify (s.has_shift g c) g⟩)

end Subspace
end LiftingProblem.BT3.FinitePart
