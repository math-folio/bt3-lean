module
public import LiftingProblem.BT3ShiftMatrix

/-! # B1. The image of a three-step corner -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

namespace Subspace

namespace Triangle
variable {D : Type u} [Ring D] [Algebra k D]

def mat (a x y z : D) : Square D 3 := !![a,0,0; x,a,0; z,y,a]

theorem add (a x y z b u v w : D) :
    mat a x y z + mat b u v w = mat (a+b) (x+u) (y+v) (z+w) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [mat]

theorem sub (a x y z b u v w : D) :
    mat a x y z - mat b u v w = mat (a-b) (x-u) (y-v) (z-w) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [mat]

theorem mul (a x y z b u v w : D) :
    mat a x y z * mat b u v w = mat (a*b) (x*b+a*u) (y*b+a*v) (z*b+y*u+a*w) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_three,mat]

theorem smul (t : k) (a x y z : D) :
    t • mat a x y z = mat (t • a) (t • x) (t • y) (t • z) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [mat]

structure HasShift (S : Subalgebra k (Square D 3)) : Prop where
  shift : mat 0 1 1 0 ∈ S
  lifts : ∀ a, ∃ x y z, mat a x y z ∈ S
  only : ∀ M ∈ S, ∃ a x y z, M = mat a x y z

variable {S : Subalgebra k (Square D 3)} (h : HasShift S)
include h

theorem corner (z : D) : mat 0 0 0 z ∈ S := by
  obtain ⟨x,y,w,t⟩ := h.lifts z
  simpa only [mul,mul_zero,zero_mul,mul_one,one_mul,zero_add,add_zero] using
    S.mul_mem (S.mul_mem t h.shift) h.shift

theorem linked (x z : D) : mat 0 x x z ∈ S := by
  obtain ⟨u,v,w,t⟩ := h.lifts x
  have b : mat 0 x x v ∈ S := by
    simpa only [mul,mul_zero,zero_mul,mul_one,one_mul,zero_add,add_zero] using S.mul_mem t h.shift
  simpa only [add,add_zero,add_sub_cancel] using S.add_mem b (corner h (z-v))

def Core (S : Subalgebra k (Square D 3)) (a t : D) := mat a 0 (-t) 0 ∈ S

theorem reduce (a x y z : D) : mat a x y z ∈ S ↔ Core S a (x-y) := by
  constructor
  · intro t
    simpa only [Core,sub,sub_zero,sub_self,neg_sub] using S.sub_mem t (linked h x z)
  · intro t
    have u := S.add_mem (show mat a 0 (-(x-y)) 0 ∈ S from t) (linked h x z)
    simpa only [add,add_zero,zero_add,neg_sub,sub_add_cancel] using u


theorem core_exists (a : D) : ∃ t, Core S a t :=
  let ⟨_,_,_,m⟩ := h.lifts a
  ⟨_,(reduce h _ _ _ _).mp m⟩

omit h in
theorem core_mul {a b x y : D} (u : Core S a x) (v : Core S b y) :
    Core S (a*b) (x*b + a*y) := by
  unfold Core at *
  simpa only [mul,zero_mul,mul_zero,zero_add,add_zero,neg_mul,mul_neg,← neg_add] using S.mul_mem u v

theorem full (g : IsField D) {x : D} (v : Core S 0 x) (n : x ≠ 0) (a b : D) : Core S a b := by
  obtain ⟨u,w⟩ := core_exists h a
  obtain ⟨y,r⟩ := g.mul_inv_cancel n
  obtain ⟨z,m⟩ := core_exists h (y*(b-u))
  have e := core_mul v m
  rw [zero_mul,zero_mul,add_zero,← mul_assoc,r,one_mul] at e
  unfold Core at *
  simpa only [add,add_zero,show -u + -(b-u) = -b by abel] using S.add_mem w e

def Leibniz (δ : D →ₗ[k] D) : Prop := ∀ a b, δ (a*b) = δ a * b + a * δ b

def Classification (S : Subalgebra k (Square D 3)) : Prop :=
  (∀ a x y z, mat a x y z ∈ S) ∨
    ∃ δ : D →ₗ[k] D, Leibniz δ ∧ ∀ a x y z, mat a x y z ∈ S ↔ x-y = δ a

theorem classify (g : IsField D) : Classification S := by
  by_cases f : ∀ t, Core S 0 t → t = 0
  · have unique {a x y : D} (u : Core S a x) (v : Core S a y) : x = y := by
      apply sub_eq_zero.mp
      apply f
      unfold Core at *
      simpa only [sub,sub_self,neg_sub_neg,neg_sub] using S.sub_mem u v
    choose d m using core_exists h
    have a (x y) : d (x+y) = d x + d y := by
      apply unique (m _)
      unfold Core at *
      simpa only [add,add_zero,← neg_add] using S.add_mem (m x) (m y)
    have s (t : k) (x) : d (t • x) = t • d x := by
      apply unique (m _)
      unfold Core at *
      simpa only [smul,smul_zero,smul_neg,Subalgebra.mem_toSubmodule] using S.toSubmodule.smul_mem t (m x)
    let δ : D →ₗ[k] D := ⟨⟨d,a⟩,s⟩
    exact Or.inr ⟨δ,fun x y ↦ unique (m _) (core_mul (m x) (m y)),
      fun a x y z ↦ (reduce h _ _ _ _).trans
        ⟨fun t ↦ unique t (m a),fun t ↦ t.symm ▸ (show Core S a (δ a) from m a)⟩⟩
  · push Not at f
    obtain ⟨x,hx,n⟩ := f
    exact Or.inl fun a u v z ↦ (reduce h _ _ _ _).mpr (full h g hx n a _)

end Triangle
end Subspace
end LiftingProblem.BT3.FinitePart
