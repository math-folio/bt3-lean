module
public import LiftingProblem.BT3LayerSplit

/-! # B. The cost of successive radical quotients -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

namespace Subspace

structure Cost (l d v b : ℕ) : Prop where
  left : l ∣ v
  right : d ∣ v
  left_le : l * v ≤ b
  right_le : d * v ≤ b
  different : l ≠ d → 2*l*d ≤ b

namespace Cost
variable {l d v w b c : ℕ}

theorem single (p : 0 < v) (x : l ∣ v) (y : d ∣ v) : Cost l d v (v^2) := by
  have u := Nat.le_of_dvd p x
  have r := Nat.le_of_dvd p y
  rw [sq]
  refine ⟨x,y,Nat.mul_le_mul_right v u,Nat.mul_le_mul_right v r,fun e ↦ ?_⟩
  by_cases a : 2*l ≤ v
  · exact Nat.mul_le_mul a r
  have g := Nat.eq_of_dvd_of_lt_two_mul p.ne' x (lt_of_not_ge a)
  have s : 2*d ≤ v := le_of_not_gt fun h ↦ e
    (g.symm.trans (Nat.eq_of_dvd_of_lt_two_mul p.ne' y h))
  rw [show 2*l*d = l*(2*d) by ring]
  exact Nat.mul_le_mul u s

theorem add (h : Cost l d v b) (g : Cost l d w c) : Cost l d (v+w) (b+c) :=
  ⟨dvd_add h.left g.left,dvd_add h.right g.right,
    (Nat.mul_add l v w).trans_le (Nat.add_le_add h.left_le g.left_le),
    (Nat.mul_add d v w).trans_le (Nat.add_le_add h.right_le g.right_le),
    fun e ↦ (h.different e).trans (Nat.le_add_right _ _)⟩

theorem two (h : Cost l d v b) (g : Cost l d w c) (e : l ≠ d) : 4*l*d ≤ b+c :=
  (show 4*l*d = 2*l*d + 2*l*d by ring).trans_le (Nat.add_le_add (h.different e) (g.different e))

theorem small (p : 0 < v) (x : l ∣ v) (y : d ∣ v) (z : v^2 < 4*l*d) :
    v = l ∨ v = d := by
  by_cases a : v < 2*l
  · exact Or.inl (Nat.eq_of_dvd_of_lt_two_mul p.ne' x a)
  by_cases b : v < 2*d
  · exact Or.inr (Nat.eq_of_dvd_of_lt_two_mul p.ne' y b)
  exact False.elim (z.not_ge (by
    rw [sq,show 4*l*d = 2*l*(2*d) by ring]
    exact Nat.mul_le_mul (le_of_not_gt a) (le_of_not_gt b)))

end Cost

variable {R D V : Type u} [Ring R] [Ring D] [Algebra k R] [Algebra k D]
  [AddCommGroup V] [Module k V]

variable {l : R →ₐ[k] Module.End k V} {d : D →ₐ[k] Module.End k V}
  {P Q : Submodule k V}

theorem scalar_dvd (f : IsField D) (d : D →ₐ[k] Module.End k V) :
    finrank k D ∣ finrank k V := by
  let _ := f.toField
  let _ : Module D V := Module.compHom V d.toRingHom
  let _ : IsScalarTower k D V := IsScalarTower.of_algebraMap_smul fun t x ↦
    DFunLike.congr_fun (d.commutes t) x
  exact ⟨finrank D V,(Module.finrank_mul_finrank k D V).symm⟩

def Killed (l : R →ₐ[k] Module.End k V) := ∀ r ∈ Ring.jacobson R, l r = 0

theorem head_dvd (f : IsField (Head R)) (h : Killed l) :
    finrank k (Head R) ∣ finrank k V :=
  scalar_dvd f (Ideal.Quotient.liftₐ _ l h)


variable [Module.Finite k D] [Module.Finite k V] [Nontrivial V]

theorem costs {M : Type u} [AddCommGroup M] [Module k M] [Module.Finite k M] [Nontrivial M]
    {l : R →ₐ[k] Module.End k M} {d : D →ₐ[k] Module.End k M} (f : IsField (Head R)) (g : IsField D)
    (e : ∀ r s, Commute (l r) (d s)) :
    ∃ b, Test l d (2*finrank k D) (b*finrank k D) ∧
      Cost (finrank k (Head R)) (finrank k D) (finrank k M) b ∧
      (finrank k (Head R) ≠ finrank k D →
        b < 4 * finrank k (Head R) * finrank k D →
        Killed l ∧ (finrank k M = finrank k (Head R) ∨ finrank k M = finrank k D)) := by
  by_cases z : Killed l
  · have x := head_dvd f z
    have y := scalar_dvd g d
    exact ⟨_,Test.single e z,Cost.single finrank_pos x y,fun _ h ↦
      ⟨z,Cost.small finrank_pos x y h⟩⟩
  obtain ⟨P,proper,a,b,rad,zero⟩ := radical_space e
  have nz : P ≠ ⊥ := mt zero.mp z
  have : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr nz
  obtain ⟨Q,u,h⟩ := invariant_complement g b
  have nq : Q ≠ ⊥ := by
    intro v
    have m := h.sup_eq_top
    rw [v,bot_sup_eq] at m
    exact proper m
  have : Nontrivial Q := Submodule.nontrivial_iff_ne_bot.mpr nq
  have kill : Killed (quotAct a h) := fun r j ↦ LinearMap.ext fun x ↦
    Submodule.projectionOnto_apply_of_mem_right h (rad r j x.val)
  have top := Test.single (quot_commute a b h e) kill
  have co := Cost.single finrank_pos (head_dvd f kill) (scalar_dvd g (quotAct b h))
  obtain ⟨v,lower,cl,_⟩ := costs f g (sub_commute a b e)
  refine ⟨v + finrank k Q ^ 2,?_,?_,fun ne lt ↦ (lt.not_ge (cl.two co ne)).elim⟩
  · rw [Nat.add_mul]
    exact Test.split a b u h lower top
  · rw [← Submodule.finrank_add_eq_of_isCompl h.symm]
    exact cl.add co
termination_by finrank k M
decreasing_by exact Submodule.finrank_lt proper

end Subspace
end LiftingProblem.BT3.FinitePart
