module
public import LiftingProblem.BT3LayerCost

/-! # B. The possible degrees of two residue fields -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

namespace Subspace

theorem degree_small {d v : ℕ} (p : 0 < d) (q : 0 < v) (dv : d ∣ v) (h : v < 4*d) :
    v = d ∨ v = 2*d ∨ v = 3*d := by
  obtain ⟨m,rfl⟩ := dv
  rw [mul_comm d m] at *
  have u := (Nat.mul_lt_mul_right p).mp h
  have a : m ≠ 0 := fun e ↦ by rw [e,zero_mul] at q; omega
  rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with e | e | e
  · exact Or.inl (by rw [e,one_mul])
  · exact Or.inr (Or.inl (by rw [e]))
  · exact Or.inr (Or.inr (by rw [e]))

theorem quotient_degree {p a b z : ℕ} (hp : Nat.Prime p) (hz : Nat.Prime z)
    (eq : p^b = z*p^a) : p = z := by
  have w := Nat.pow_pos hp.pos (n := a)
  have s : a < b := by
    by_contra! u
    have v := Nat.pow_le_pow_right hp.pos u
    rw [eq] at v
    exact (Nat.mul_lt_mul_right w |>.mpr hz.one_lt).not_ge (by rwa [one_mul])
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le s
  rw [hn,show a+1+n = 1+n+a by omega,pow_add] at eq
  have h := Nat.mul_right_cancel w eq
  have dvd : p ∣ z := h ▸ (show p ∣ p^(1+n) from by rw [pow_add,pow_one]; exact dvd_mul_right _ _)
  exact ((Nat.dvd_prime hz).mp dvd).resolve_left hp.ne_one

theorem degree_char [IsSepClosed k] {D L : Type u} [Ring D] [Ring L]
    [Algebra k D] [Algebra k L] [Module.Finite k D] [Module.Finite k L]
    (f : IsField D) (g : IsField L) {z : ℕ} (hz : Nat.Prime z)
    (e : finrank k L = z * finrank k D) : CharP k z := by
  let _ := f.toField
  let _ := g.toField
  obtain ⟨p,h⟩ := ExpChar.exists k
  obtain ⟨a,u⟩ := IsPurelyInseparable.finrank_eq_pow k D p
  obtain ⟨b,v⟩ := IsPurelyInseparable.finrank_eq_pow k L p
  rw [u,v] at e
  cases h with
  | zero =>
    simp only [one_pow,mul_one] at e
    exact (hz.ne_one e.symm).elim
  | prime hp =>
    have he := quotient_degree hp hz e
    subst z
    infer_instance


variable {L D R V : Type u} [Ring L] [Ring D] [Ring R] [Algebra k L] [Algebra k D]
  [Algebra k R] [AddCommGroup V] [Module k V]

def DegreeJump (k : Type u) [Field k] (v d : ℕ) : Prop :=
  (v = 2*d ∧ CharP k 2) ∨ (v = 3*d ∧ CharP k 3)

theorem jump [IsSepClosed k] [Module.Finite k L] [Module.Finite k D]
    (f : IsField D) (g : IsField L) (v : ℕ) (m : v = finrank k L)
    (ne : finrank k L ≠ finrank k D) (y : finrank k D ∣ v) (u : v < 4 * finrank k D) :
    DegreeJump k v (finrank k D) := by
  subst v
  have := f.nontrivial
  have := g.nontrivial
  rcases (degree_small finrank_pos finrank_pos y u).resolve_left ne with a | a
  · exact Or.inl ⟨a,degree_char f g Nat.prime_two a⟩
  · exact Or.inr ⟨a,degree_char f g Nat.prime_three a⟩

def Shape (l : R →ₐ[k] Module.End k V) (D : Type u) [Ring D] [Algebra k D] : Prop :=
  let v := finrank k V
  let a := finrank k (Head R)
  let b := finrank k D
  (a = b ∧ (v = b ∨ v = 2*b ∨ v = 3*b)) ∨
    (Killed l ∧ ((v = a ∧ DegreeJump k a b) ∨ (v = b ∧ DegreeJump k b a)))

theorem shape_of_tests [IsSepClosed k] [Module.Finite k R] [Module.Finite k D]
    [Module.Finite k V] [Nontrivial V] {l : R →ₐ[k] Module.End k V} {d : D →ₐ[k] Module.End k V}
    (f : IsField (Head R)) (g : IsField D) (e : ∀ r s, Commute (l r) (d s))
    (lim : ∀ b, Test l d (2*finrank k D) (b*finrank k D) →
      b < 4 * finrank k (Head R) * finrank k D) : Shape l D := by
  obtain ⟨b,t,h,s⟩ := costs f g e
  have w := lim b t
  have := f.nontrivial
  have := g.nontrivial
  have v := h.left_le.trans_lt w
  rw [show 4 * finrank k (Head R) * finrank k D =
    finrank k (Head R) * (4 * finrank k D) by ring] at v
  have u := (Nat.mul_lt_mul_left (show 0 < finrank k (Head R) from finrank_pos)).mp v
  by_cases he : finrank k (Head R) = finrank k D
  · exact Or.inl ⟨he,degree_small finrank_pos finrank_pos h.right u⟩
  obtain ⟨z,m⟩ := s he w
  refine Or.inr ⟨z,?_⟩
  rcases m with a | a
  · exact Or.inl ⟨a,jump g f _ rfl he (a ▸ h.right) (a ▸ u)⟩
  · have y := h.right_le.trans_lt w
    rw [mul_comm (finrank k D)] at y
    have r := (Nat.mul_lt_mul_right (show 0 < finrank k D from finrank_pos)).mp y
    exact Or.inr ⟨a,jump f g _ rfl (Ne.symm he) (a ▸ h.left) (a ▸ r)⟩

end Subspace
end LiftingProblem.BT3.FinitePart
