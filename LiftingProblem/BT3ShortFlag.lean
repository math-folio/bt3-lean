module
public import LiftingProblem.BT3Adjacent

/-! # B1. One radical element shifting every layer of a short flag -/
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

variable {n : ℕ}

structure Series (l : R →ₐ[k] Module.End k V) (d : D →ₐ[k] Module.End k V)
    (i : Head R ≃ₐ[k] D) (P : Submodule k V) (n : ℕ) where
  atN : ℕ → Submodule k V
  start : atN 0 = P
  stop : atN n = ⊥
  stable : ∀ j, j ≤ n → Stable l d (atN j)
  step : ∀ j, j < n → Step l d i (atN j) (atN (j+1))

variable [Module.Finite k V] [Module.Finite k D]

theorem series_exists (flag : ∀ P, Stable l d P → P ≠ ⊥ → ∃ Q, Step l d i P Q)
    (g : IsField D) (a : Stable l d P) (dim : finrank k P = n * finrank k D) :
    Nonempty (Series l d i P n) := by
  have := g.nontrivial
  have pd : 0 < finrank k D := finrank_pos
  induction n generalizing P with
  | zero =>
    have e := Submodule.finrank_eq_zero.mp (dim.trans (zero_mul _))
    exact ⟨⟨fun _ ↦ P,rfl,e,fun _ _ ↦ a,fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩⟩
  | succ n ih =>
    have ne : P ≠ ⊥ := mt Submodule.finrank_eq_zero.mpr
      (dim.trans_gt (Nat.mul_pos (Nat.succ_pos _) pd)).ne'
    obtain ⟨Q,h⟩ := flag P a ne
    have q : finrank k Q = n * finrank k D :=
      Nat.add_right_cancel (h.2.2.1.trans (dim.trans (Nat.succ_mul _ _)))
    obtain ⟨s⟩ := ih h.1 q
    refine ⟨⟨fun j ↦ Nat.casesOn j P s.atN,rfl,s.stop,?_,?_⟩⟩
    · rintro (_|j) b
      · exact a
      · exact s.stable j (Nat.le_of_succ_le_succ b)
    · rintro (_|j) b
      · change Step l d i P (s.atN 0)
        rw [s.start]
        exact h
      · exact s.step j (Nat.lt_of_succ_lt_succ b)

namespace Series

variable (s : Series l d i P n)
omit [Module.Finite k V] in
theorem strict (g : IsField D) {j : ℕ} (b : j < n) :
    s.atN (j+1) < s.atN j := by
  have := g.nontrivial
  have h := (s.step j b).2.2.1
  have p : 0 < finrank k D := finrank_pos
  exact lt_of_le_of_ne (s.step j b).2.1 (fun e ↦ by rw [e] at h; omega)

theorem shift (t : Limit l d) (f : IsField (Head R)) (g : IsField D)
    (c : ∀ r y, Commute (l r) (d y)) (eq : finrank k (Head R) = finrank k D)
    (b : n ≤ 3) : ∃ r ∈ Ring.jacobson R,
      ∀ j, j+1 < n → Moves l r (s.atN j) (s.atN (j+2)) := by
  have m (j : ℕ) (h : j+1 < n) : ∃ r ∈ Ring.jacobson R, Moves l r (s.atN j) (s.atN (j+2)) :=
    (s.step j (by omega)).moves (s.step (j+1) h) (s.stable j (by omega)) t f g c eq
  by_cases u : 1 < n
  · obtain ⟨r,a,v⟩ := m 0 u
    by_cases y : 2 < n
    · obtain ⟨w,k,p⟩ := m 1 y
      obtain ⟨z,l,g,h⟩ := simultaneous a k v p
      exact ⟨z,l,fun j o ↦ by rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
                              · exact g
                              · exact h⟩
    · exact ⟨r,a,fun j o ↦ (show j = 0 by omega).symm ▸ v⟩
  · exact ⟨0,zero_mem _,fun j o ↦ by omega⟩

end Series
end Subspace
end LiftingProblem.BT3.FinitePart
