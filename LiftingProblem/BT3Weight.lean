module
public import LiftingProblem.BT3Separate

/-! # B. The weight of an antichain is strictly less than four -/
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

namespace Direct
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ι → Obj k A}
    {H : ∀ i, Family W (M i)} {E : ι → Type u}
    [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)]

variable (w : ∀ i, Section B (H i) U (E i))

def weight (k : Type u) [Field k] (L D E : Type u) [Ring L] [Ring D] [Algebra k L]
    [Algebra k D] [AddCommGroup E] [Module k E] :=
  finrank k E / finrank k L * (finrank k E / finrank k D)

omit [DecidableEq ι] in
theorem optimize (l : ι → ℕ) (d : ℕ) (v : ι → ℕ)
    (pd : 0 < d) (p : ∀ i, 0 < v i) (a : ∀ i, l i ∣ v i) (b : ∀ i, d ∣ v i)
    (h : ∀ n : ι → ℕ, (∀ i, n i ≠ 0) →
      2 * (∑ i, n i * v i) < (∑ i, n i * n i * l i) + 2*2*d) :
    (∑ i, v i / l i * (v i / d)) < 4 := by
  let n := fun i ↦ v i / l i
  have e (i) : n i * l i = v i := Nat.div_mul_cancel (a i)
  have t := h n (fun i u ↦ (p i).ne' ((e i).symm.trans (by rw [u,zero_mul])))
  have r : (∑ i, n i*n i*l i) = ∑ i, n i*v i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc,e]
  rw [r,two_mul] at t
  apply (Nat.mul_lt_mul_right pd).mp
  rw [Finset.sum_mul]
  have s : (∑ i, n i * (v i / d) * d) = ∑ i, n i * v i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc,Nat.div_mul_cancel (b i)]
  exact s.trans_lt (Nat.lt_of_add_lt_add_left t)

theorem separate_weight [IsSepClosed k] [Infinite k] [∀ i, Module.Finite k (E i)]
    [∀ i, Nontrivial (E i)] (t : Torsion C) (ra : ResidueAction C W B U)
    (m : Indecomposable A U.V) (nf : FiberNF C W B U) (members : ∀ i, M i ∈ C)
    (h : Separate w) (e : Distinct B H) :
    (∑ i, weight k (Head (corner B (H i))) (Residue U) (E i)) < 4 := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp
  | inr _ =>
    have := (test_field m).nontrivial
    exact optimize (fun i ↦ finrank k (Head (corner B (H i)))) (finrank k (Residue U))
      (fun i ↦ finrank k (E i)) finrank_pos (fun _ ↦ finrank_pos)
      (fun i ↦ scalar_dvd (corner_field (e.atom i)) (w i).l)
      (fun i ↦ scalar_dvd (test_field m) (w i).d)
      (fun n pos ↦ separate_test n w t ra m nf members h e pos 2)

end Direct
end Extension
end LiftingProblem.BT3.FinitePart
