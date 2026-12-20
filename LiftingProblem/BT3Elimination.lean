module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integer

/-! # Generic row implications on arbitrary coefficient modules (BT3 §36)

A linear consequence of a finite system over the fraction field holds
after clearing a single denominator, uniformly in the coefficient module.
This also works for the rectangular system before eliminating the top rows.
-/

public section
set_option autoImplicit false
set_option warningAsError true

namespace LiftingProblem.BT3
open LinearMap Matrix

theorem factor_rows {K X Y Z : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    (A : X →ₗ[K] Y) (B : X →ₗ[K] Z) (h : A.ker ≤ B.ker) :
    ∃ D : Y →ₗ[K] Z, D.comp A = B :=
  let ⟨s, hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  let ⟨D, hd⟩ := (B.comp s).exists_extend
  ⟨D, LinearMap.ext fun x ↦
    have eq : A (s (A.rangeRestrict x)) = A x :=
      congrArg A.range.subtype (LinearMap.congr_fun hs (A.rangeRestrict x))
    (LinearMap.congr_fun hd (A.rangeRestrict x)).trans
      (sub_mem_ker_iff.mp (h (sub_mem_ker_iff.mpr eq)))⟩

variable {R : Type*} [CommRing R] {l m n : Type*} [Fintype m] [Fintype n]

/-- D A = d B over R, even when A has a kernel generically. -/
theorem clear_rows [IsDomain R] [Fintype l] [DecidableEq n]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (A : Matrix m n R) (B : Matrix l n R)
    (h : (toLin' (A.map (algebraMap R K))).ker ≤ (toLin' (B.map (algebraMap R K))).ker) :
    ∃ d : R, d ≠ 0 ∧ ∃ D : Matrix l m R, D * A = d • B :=
  letI := Classical.typeDecidableEq m
  let φ := algebraMap R K
  let ⟨F, hf⟩ := factor_rows _ _ h
  let C := LinearMap.toMatrix' F
  have hc : C * A.map φ = B.map φ := toLin'.injective
    ((toLin'_mul C (A.map φ)).trans
      ((congrArg (fun f ↦ f.comp (toLin' (A.map φ))) (toLin'_toMatrix' F)).trans hf))
  let ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    (fun ij : l × m ↦ C ij.1 ij.2)
  let D : Matrix l m R := Matrix.of fun i j ↦ (hd (i,j)).choose
  have he : D.map φ = d.val • C := Matrix.ext fun i j ↦ (hd (i,j)).choose_spec
  have hb : d.val • B.map φ = (d.val • B).map φ :=
    Matrix.ext fun i j ↦ (Algebra.smul_def _ _).trans (map_mul φ d.val (B i j)).symm
  ⟨d.val, mem_nonZeroDivisors_iff_ne_zero.mp d.property, D,
    Matrix.map_injective (IsFractionRing.injective R K)
      (calc
        (D * A).map φ = D.map φ * A.map φ := Matrix.map_mul
        _ = (d.val • C) * A.map φ := congrArg (· * A.map φ) he
        _ = d.val • (C * A.map φ) := Matrix.smul_mul _ _ _
        _ = d.val • B.map φ := congrArg (d.val • ·) hc
        _ = _ := hb)⟩

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- The entries of the unknown vector can be maps of arbitrary multiplicity. -/
@[expose] def rows (A : Matrix m n R) (v : n → M) (i : m) : M :=
  ∑ j, A i j • v j

theorem rows_mul (D : Matrix l m R) (A : Matrix m n R) (v : n → M) :
    rows (D * A) v = rows D (rows A v) :=
  funext fun i ↦
    calc
      _ = ∑ j, ∑ k, D i k • A k j • v j :=
        Finset.sum_congr rfl fun j _ ↦
          (congrArg (· • v j) Matrix.mul_apply).trans
            (Finset.sum_smul.trans (Finset.sum_congr rfl fun _ _ ↦ mul_smul _ _ _))
      _ = ∑ k, ∑ j, D i k • A k j • v j := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum.symm

theorem kill_rows {d : R} {D : Matrix l m R} {A : Matrix m n R} {B : Matrix l n R}
    (eq : D * A = d • B) {v : n → M} (hv : rows A v = 0) (i : l) :
    d • rows B v i = 0 :=
  calc
    _ = rows (d • B) v i := Finset.smul_sum.trans
      (Finset.sum_congr rfl fun j _ ↦ (mul_smul d (B i j) (v j)).symm)
    _ = rows D (rows A v) i := congrFun ((congrArg (fun C ↦ rows C v) eq.symm).trans
      (rows_mul D A v)) i
    _ = 0 := (congrArg (fun x ↦ rows D x i) hv).trans (by simp [rows])

universe w

/-- The denominator precedes the quantifier over coefficient modules.
For §36.3 take B to be projection to the lower rows. -/
theorem universal_annihilator [IsDomain R] [Fintype l] [DecidableEq n]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (A : Matrix m n R) (B : Matrix l n R)
    (h : (toLin' (A.map (algebraMap R K))).ker ≤ (toLin' (B.map (algebraMap R K))).ker) :
    ∃ d : R, d ≠ 0 ∧ ∀ (N : Type w) [AddCommGroup N] [Module R N] (v : n → N),
      rows A v = 0 → ∀ i, d • rows B v i = 0 :=
  let ⟨d, hd, _, eq⟩ := clear_rows K A B h
  ⟨d, hd, fun _ _ _ _ hv ↦ kill_rows eq hv⟩

/-- §36.2. After inverting d the constant linear constraints B hold
on every solution. No flatness hypothesis is imposed on N. -/
theorem localized_constraints [IsDomain R] [Fintype l] [DecidableEq n]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (A : Matrix m n R) (B : Matrix l n R)
    (h : (toLin' (A.map (algebraMap R K))).ker ≤ (toLin' (B.map (algebraMap R K))).ker) :
    ∃ d : R, d ≠ 0 ∧ ∀ (S : Type*) [CommRing S] [Algebra R S], IsUnit (algebraMap R S d) →
      ∀ (N : Type w) [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
        (v : n → N), rows A v = 0 → rows B v = 0 :=
  let ⟨d, hd, kill⟩ := universal_annihilator.{w} K A B h
  ⟨d, hd, fun S _ _ hu N _ _ _ _ v hv ↦ funext fun i ↦
    hu.smul_eq_zero.mp ((IsScalarTower.algebraMap_smul S d (rows B v i)).trans (kill N v hv i))⟩

end LiftingProblem.BT3
