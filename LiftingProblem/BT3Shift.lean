module
public import LiftingProblem.BT3ShortFlag

/-! # B1. A cyclic basis for the radical shift -/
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

def combine (d : D →ₐ[k] Module.End k V) (v : ℕ → V) (n : ℕ) :
    (Fin n → D) →ₗ[k] V where
  toFun a := ∑ j : Fin n, d (a j) (v j)
  map_add' a b := by simp [Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum]

theorem combine_single (d : D →ₐ[k] Module.End k V) (v : ℕ → V) (j : Fin n) (t : D) :
    combine d v n (Pi.single j t) = d t (v j) := by
  change ∑ b : Fin n, d ((Pi.single j t : Fin n → D) b) (v b) = _
  rw [Finset.sum_eq_single j,Pi.single_eq_same]
  · intro b _ u
    rw [Pi.single_eq_of_ne u,map_zero,LinearMap.zero_apply]
  · simp

structure Shift (l : R →ₐ[k] Module.End k V) (d : D →ₐ[k] Module.End k V)
    (i : Head R ≃ₐ[k] D) (n : ℕ) where
  flag : Series l d i ⊤ n
  r : R
  mem : r ∈ Ring.jacobson R
  v : ℕ → V
  advance : ∀ j, l r (v j) = v (j+1)
  level : ∀ j, j < n → v j ∈ flag.atN j ∧ v j ∉ flag.atN (j+1)
  last : v n = 0
  basis : Bijective (combine d v n)

variable [Module.Finite k D] [Module.Finite k V]

theorem Series.span (s : Series l d i P n) (g : IsField D) (v : ℕ → V)
    (h : ∀ j, j < n → v j ∈ s.atN j ∧ v j ∉ s.atN (j+1))
    (j : ℕ) (b : j ≤ n) : ∀ y ∈ s.atN j,
      ∃ a : Fin n → D, combine d v n a = y ∧ ∀ z : Fin n, z.val < j → a z = 0 := by
  induction b using Nat.decreasingInduction with
  | self =>
    rw [s.stop]
    exact fun y m ↦ ⟨0,(map_zero _).trans ((Submodule.mem_bot _).mp m).symm,fun _ _ ↦ rfl⟩
  | of_succ j b ih =>
    intro y m
    obtain ⟨a,e⟩ := (s.step j b).cover (s.stable j b.le) g (h j b).1 (h j b).2 y m
    obtain ⟨x,p,q⟩ := ih _ e
    refine ⟨x + Pi.single ⟨j,b⟩ a,?_,fun z u ↦ ?_⟩
    · rw [map_add,p,combine_single]
      exact sub_add_cancel _ _
    · exact (Pi.add_apply _ _ _).trans (by rw [q z (by omega),Pi.single_eq_of_ne
        (show z ≠ ⟨j,b⟩ from fun a ↦ u.ne (congrArg Fin.val a)),add_zero])

theorem shift_exists (s : Series l d i ⊤ n) (t : Limit l d) (f : IsField (Head R))
    (g : IsField D) (c : ∀ r y, Commute (l r) (d y)) (eq : finrank k (Head R) = finrank k D)
    (u : 0 < n) (b : n ≤ 3) (dim : finrank k V = n * finrank k D) :
    Nonempty (Shift l d i n) := by
  obtain ⟨r,m,h⟩ := s.shift t f g c eq b
  obtain ⟨x,a,o⟩ := IsConcreteLE.exists_of_lt (s.strict g u)
  let v := fun j : ℕ ↦ (l r ^ j) x
  have adv (j) : l r (v j) = v (j+1) := by unfold v; rw [pow_succ']; rfl
  have w (j) (p : j < n) : v j ∈ s.atN j ∧ v j ∉ s.atN (j+1) := by
    induction j with
    | zero => unfold v; rw [pow_zero]; exact ⟨a,o⟩
    | succ j ih =>
      have step := s.step j (by omega)
      obtain ⟨v1,v2⟩ := ih (by omega)
      rw [← adv]
      exact ⟨step.rad r m _ v1,
        step.move_every (s.step _ p) (s.stable j (by omega)) g c m (h _ p) v1 v2⟩
  have last : v n = 0 := by
    have y := (s.step (n-1) (by omega)).rad r m _ (w (n-1) (by omega)).1
    rw [adv,Nat.sub_add_cancel u,s.stop] at y
    exact (Submodule.mem_bot k).mp y
  have sur : Surjective (combine d v n) := fun y ↦
    let ⟨a,p,_⟩ := s.span g v w 0 (Nat.zero_le _) y (s.start.symm ▸ Submodule.mem_top)
    ⟨a,p⟩
  have e : finrank k (Fin n → D) = finrank k V := by
    simp only [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,dim]
  exact ⟨⟨s,r,m,v,adv,w,last,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mpr sur,sur⟩⟩

end Subspace
end LiftingProblem.BT3.FinitePart
