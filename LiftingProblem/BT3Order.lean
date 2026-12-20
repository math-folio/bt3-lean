module

public import LiftingProblem.BT3Rows
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Algebraic.Basic

/-! # The finite free order in BT3 §36.3

The order need not be commutative. Instead of choosing a maximal ideal
avoiding a denominator, contract radical scalars using one basis coordinate.
-/

public section
set_option autoImplicit false
set_option warningAsError true

namespace LiftingProblem.BT3

section Order

variable (R O : Type*) [CommRing R] [Ring O] [Algebra R O] [Module.Free R O]
  [Nontrivial O]

theorem unit_of_scalar_right_inverse (a : R) (z : O) (hz : a • z = 1) : IsUnit a :=
  let b := Module.Free.chooseBasis R O
  let i := Classical.arbitrary (Module.Free.ChooseBasisIndex R O)
  have h : a • (z * b i) = b i := (smul_mul_assoc a z (b i)).symm.trans
    ((congrArg (· * b i) hz).trans (one_mul _))
  have hi : b.coord i (b i) = 1 := by simp [Module.Basis.coord_apply]
  isUnit_of_dvd_one ⟨b.coord i (z * b i), hi.symm.trans
    ((congrArg (b.coord i) h.symm).trans (map_smul (b.coord i) a _))⟩

theorem radical_scalar {a : R} (ha : algebraMap R O a ∈ Ring.jacobson O) :
    a ∈ Ring.jacobson R :=
  Ring.mem_jacobson_iff.mpr fun y ↦
    let ⟨z, hz⟩ := Ideal.mem_jacobson_iff.mp
      (show algebraMap R O a ∈ (⊥ : Ideal O).jacobson from (Ideal.jacobson_bot (R := O)).symm ▸ ha)
      (algebraMap R O y)
    have eq := sub_eq_zero.mp ((Submodule.mem_bot _).mp hz)
    unit_of_scalar_right_inverse R O _ z
      (calc
        (a * y + 1) • z = z * algebraMap R O (a * y + 1) :=
          (Algebra.smul_def _ _).trans (Algebra.commutes _ _)
        _ = z * algebraMap R O y * algebraMap R O a + z :=
          by rw [mul_comm a y, map_add, map_one, map_mul, mul_add, mul_one, mul_assoc]
        _ = 1 := eq)

/-- Apply to the image order over k[t,1/c]. Only the Jacobson and
reduced properties of this base and the finite free module are needed. -/
theorem order_semiprimitive [Nontrivial R] [IsJacobsonRing R] [IsReduced R]
    [Module.Finite R O] [NoZeroDivisors O] : Ring.jacobson O = ⊥ :=
  eq_bot_iff.mpr fun a ha ↦ (Submodule.mem_bot _).mpr (Classical.byContradiction fun hn ↦
    letI := Algebra.IsIntegral.of_finite R O
    let ⟨d, hd, b, he⟩ :=
      (Algebra.IsIntegral.isIntegral (R := R) a).isAlgebraic.exists_ne_zero_dvd
        (mem_nonZeroDivisors_of_ne_zero hn)
    have hm : algebraMap R O d ∈ Ring.jacobson O :=
      he.symm ▸ (Ring.jacobson O).mul_mem_right b ha
    have hr : Ring.jacobson R = ⊥ :=
      Ideal.jacobson_bot.symm.trans ((inferInstance : IsJacobsonRing R).out Ideal.isRadical_bot)
    hd ((Submodule.mem_bot _).mp (hr ▸ radical_scalar R O hm)))

end Order

universe u v w
open Cardinal

variable {A k ι : Type u} [Ring A] [Field k] [Algebra k A] [Module.Finite k A] [Infinite ι]

/-- An order finite over the localized polynomial ring is automatically
free if the scalars embed and the order has no zero divisors. -/
theorem localized_order (c : Polynomial k) (hc : c ≠ 0)
    (R O : Type*) [CommRing R] [Algebra (Polynomial k) R] [IsLocalization.Away c R]
    [Ring O] [Nontrivial O] [NoZeroDivisors O] [Algebra R O] [Module.Finite R O]
    (inj : Function.Injective (algebraMap R O)) : Ring.jacobson O = ⊥ :=
  letI := IsLocalization.Away.isDomain R hc
  letI : IsPrincipalIdealRing R := ⟨fun J ↦
    (IsLocalization.map_under (Submonoid.powers c) R J) ▸
      (IsPrincipalIdealRing.principal (J.under (Polynomial k))).map_ringHom
        (algebraMap (Polynomial k) R)⟩
  letI : Module.IsTorsionFree R O := Module.IsTorsionFree.of_smul_eq_zero fun r m h ↦
    (mul_eq_zero.mp ((Algebra.smul_def r m).symm.trans h)).imp_left
      (fun h' ↦ inj (h'.trans (map_zero _).symm))
  letI : IsJacobsonRing R := isJacobsonRing_localization c
  order_semiprimitive R O

/-- Combine the order calculation with the row calculation of §36.3.
The quotient map from the integral representatives must be onto. -/
theorem count_from_order_rows
    (W : Type u) [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
    [Module.Finite k W] (X : (ι → k) → Type u)
    [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)] [∀ i, Module A (X i)]
    [∀ i, IsScalarTower k A (X i)] {O : Type v} [Ring O] [NoZeroDivisors O]
    [Nontrivial O] (c : Polynomial k) (hc : c ≠ 0)
    (R : Type*) [CommRing R] [Algebra (Polynomial k) R] [IsLocalization.Away c R]
    [Algebra R O] [Module.Finite R O] (inj : Function.Injective (algebraMap R O))
    {Z : Type w} [Ring Z] (π : Z →+* O) (sur : Function.Surjective π) (r : ∀ i, Z →+* Module.End A (X i))
    {I : (ι → k) → Type u} (U : ∀ i, Submodule A (X i))
    (e : ∀ i, U i ≃ₗ[A] (I i →₀ W))
    (hd : ∀ i, Module.rank k (X i) = #ι) (hw : ∀ i, Receives W (U i))
    (hp : ∀ i (p : X i →ₗ[A] W) (j : I i),
      p.comp (column (e i) j) ∈ Ring.jacobson (Module.End A W))
    (hl : ∀ i (f : Module.End A (X i)), ∃ z : Z, ∀ x, (f - r i z) x ∈ U i)
    (hk : ∀ i z, (∀ x, r i z x ∈ U i) ↔ π z = 0)
    (he : ∀ i j, i ≠ j → ∀ (f : X i →ₗ[A] X j) x, f x ∈ U j) :
    (∀ i, Indecomposable A (X i)) ∧ PairwiseNoniso A X ∧
    (∀ i, #(X i) = max #ι #k) ∧ #(ι → k) = #k ^ #ι ∧
    (∀ i, (imageIdeal (hw i) (e i)) ^ ((Module.length A W).toNat + 1) = ⊥) ∧
    (∀ i, ∃ q : Module.End A (X i) →+* O, q.comp (r i) = π ∧
      (∀ f, q f = 0 ↔ Through.{u,u,u,u} W f) ∧
      Ring.jacobson (Module.End A (X i)) = RingHom.ker q) ∧
    ∀ (β : Type u) (Y : β → Type u)
      [∀ j, AddCommGroup (Y j)] [∀ j, Module k (Y j)] [∀ j, Module A (Y j)]
      [∀ j, IsScalarTower k A (Y j)], (∀ j, Module.rank k (Y j) = #ι) →
      PairwiseNoniso A Y → #β ≤ #(ι → k) :=
  let ⟨ind, dis, card, size, nil, quot, bound⟩ :=
    count_from_rows W X π r U e hd hw hp hl hk he
  ⟨ind, dis, card, size, nil, fun i ↦
    let ⟨q, hq, ker, rad⟩ := quot i
    ⟨q, hq, ker, rad sur (localized_order c hc R O inj)⟩, bound⟩

end LiftingProblem.BT3
