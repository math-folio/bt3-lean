module
public import LiftingProblem.BT3SubspaceStep

/-! # B. Finite-dimensional domains over a separably closed field -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

namespace Subspace

variable (k) {R : Type u} [Ring R] [Algebra k R]

def ad (x : R) : Module.End k R := mulLeft k x - mulRight k x

theorem ad_apply (x y : R) : ad k x y = x*y - y*x := rfl

variable [IsDomain R] [Module.Finite k R] [IsSepClosed k]
include k

theorem nil_ad (x : R) : IsNilpotent (ad k x) := by
  obtain ⟨q,hq⟩ := ExpChar.exists k
  have : ExpChar (Module.End k R) q :=
    expChar_of_injective_ringHom (algebraMap k (Module.End k R)).injective q
  obtain ⟨n,a,ha⟩ := IsPurelyInseparable.pow_mem k q x
  have com : Commute (mulLeft k x) (mulRight k x) :=
    LinearMap.ext fun y ↦ (mul_assoc x y x).symm
  have l (m : ℕ) (y : R) : ((mulLeft k x)^m) y = x^m * y := by
    induction m with
    | zero => rw [pow_zero,pow_zero,one_mul]; rfl
    | succ m ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,ih,mulLeft_apply,mul_assoc]
  have r (m : ℕ) (y : R) : ((mulRight k x)^m) y = y * x^m := by
    induction m with
    | zero => rw [pow_zero,pow_zero,mul_one]; rfl
    | succ m ih => rw [pow_succ',pow_succ x,mul_apply_eq_comp,ih,mulRight_apply,mul_assoc]
  refine ⟨q^n,?_⟩
  rw [ad,sub_pow_expChar_pow_of_commute q n com]
  exact sub_eq_zero.mpr (LinearMap.ext fun y ↦ by rw [l,r,← ha,Algebra.commutes])

theorem not_fixed (x y : R) (h : ad k x y = y) : y = 0 := by
  have p (n : ℕ) : (ad k x ^ n) y = y := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,h]
  obtain ⟨n,e⟩ := nil_ad k x
  exact (p n).symm.trans (DFunLike.congr_fun e _)

theorem square_zero (x y : R) (h : ad k x (ad k x y) = 0) : ad k x y = 0 := by
  let z := ad k x y
  by_contra n
  have inj : Injective (mulLeft k z) := fun _ _ e ↦ mul_left_cancel₀ n e
  obtain ⟨t,e⟩ := (LinearMap.injective_iff_surjective.mp inj) x
  change z*t = x at e
  have zx : x*z = z*x := sub_eq_zero.mp h
  have tx : t*x = x*t := mul_left_cancel₀ n (by
    change z*(t*x) = z*(x*t)
    rw [← mul_assoc,e,← mul_assoc,zx.symm,mul_assoc,e])
  have ne : x ≠ 0 := fun a ↦ n (by rw [ad_apply,a,zero_mul,mul_zero,sub_zero])
  apply ne
  apply not_fixed k (-(y*t))
  rw [ad_apply,neg_mul,mul_neg,neg_sub_neg,← mul_assoc, mul_assoc y t x,tx,← mul_assoc,
    ← sub_mul]
  exact e

theorem commutative (x y : R) : x*y = y*x := by
  obtain ⟨n,e⟩ := nil_ad k x
  have z : (ad k x ^ (n+1)) y = 0 := by rw [pow_succ,e,zero_mul]; rfl
  clear e
  induction n with
  | zero => rw [zero_add,pow_one] at z; exact sub_eq_zero.mp z
  | succ n ih =>
    apply ih
    rw [pow_succ',mul_apply_eq_comp]
    apply square_zero k
    rwa [pow_succ',pow_succ' (ad k x) n,mul_apply_eq_comp,mul_apply_eq_comp] at z

end Subspace
end LiftingProblem.BT3.FinitePart
