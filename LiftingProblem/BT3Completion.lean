module

public import LiftingProblem.BT3Elimination

/-! # Completing the top rows in §36.3, including on nonflat modules

A generalized inverse over the fraction field only involves the input
variable. Clearing its denominators produces a single element of the
one-variable ring, independent of the two-variable coefficient module.
-/

public section
set_option autoImplicit false
set_option warningAsError true

namespace LiftingProblem.BT3
open LinearMap Matrix

theorem inner_inverse {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (A : X →ₗ[K] Y) :
    ∃ C : Y →ₗ[K] X, (A.comp C).comp A = A :=
  let ⟨s, hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  let ⟨C, hc⟩ := s.exists_extend
  ⟨C, LinearMap.ext fun x ↦
    (congrArg A (LinearMap.congr_fun hc (A.rangeRestrict x))).trans
      (congrArg A.range.subtype (LinearMap.congr_fun hs (A.rangeRestrict x)))⟩

variable {R m n : Type*} [CommRing R] [Fintype m] [Fintype n]

theorem clear_inner_inverse [IsDomain R] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (A : Matrix m n R) :
    ∃ d : R, d ≠ 0 ∧ ∃ C : Matrix n m R, A * C * A = d • A := by
  classical
  let φ := algebraMap R K
  let E := A.map φ
  obtain ⟨F, hF⟩ := inner_inverse (toLin' E)
  let G := LinearMap.toMatrix' F
  have hg : E * G * E = E := by
    apply toLin'.injective
    rw [toLin'_mul, toLin'_mul, toLin'_toMatrix' F]
    exact hF
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    (fun ij : n × m ↦ G ij.1 ij.2)
  let C : Matrix n m R := Matrix.of fun i j ↦ (hd (i,j)).choose
  have he : C.map φ = d.val • G := Matrix.ext fun i j ↦ (hd (i,j)).choose_spec
  refine ⟨d.val, mem_nonZeroDivisors_iff_ne_zero.mp d.property, C,
    Matrix.map_injective (IsFractionRing.injective R K) ?_⟩
  calc
    (A * C * A).map φ = E * C.map φ * E := by rw [Matrix.map_mul, Matrix.map_mul]
    _ = E * (d.val • G) * E := by rw [he]
    _ = d.val • (E * G * E) := by rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = d.val • E := by rw [hg]
    _ = (d.val • A).map φ :=
      Matrix.ext fun i j ↦ (Algebra.smul_def _ _).trans (map_mul φ d.val (A i j)).symm

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- A solution of A y = b gives the reduced equation A C b = d b. -/
theorem necessary_rows {A : Matrix m n R} {C : Matrix n m R} {d : R}
    (h : A * C * A = d • A) (y : n → M) :
    rows (A * C) (rows A y) = d • rows A y := by
  rw [← rows_mul, h]
  exact funext fun i ↦ (Finset.smul_sum.trans
    (Finset.sum_congr rfl fun j _ ↦ (mul_smul d (A i j) (y j)).symm)).symm

variable {S : Type*} [CommRing S] [Algebra R S] [Module S M] [IsScalarTower R S M]

theorem solve_rows {A : Matrix m n R} {C : Matrix n m R} {d : R}
    (u : S) (hu : u * algebraMap R S d = 1) (U : Submodule S M)
    (b : m → M) (hb : ∀ i, b i ∈ U) (he : rows (A * C) b = d • b) :
    ∃ y : n → M, (∀ j, y j ∈ U) ∧ rows A y = b := by
  refine ⟨fun j ↦ u • rows C b j, fun j ↦ U.smul_mem _ ?_, ?_⟩
  · exact U.sum_mem fun i _ ↦ (IsScalarTower.algebraMap_smul S (C j i) (b i)) ▸
      U.smul_mem (algebraMap R S (C j i)) (hb i)
  · funext i
    calc
      _ = u • rows A (rows C b) i := by
        unfold rows
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
      _ = u • (d • b i) := congrArg (u • ·) (congrFun ((rows_mul A C b).symm.trans he) i)
      _ = b i := by rw [← IsScalarTower.algebraMap_smul S d (b i), ← mul_smul, hu, one_smul]

universe v w

/-- With b = -B Z, any completion of Z can be replaced by one in U.
For scalar-valued Z take U to be the submodule of scalar maps. -/
theorem complete_rows [IsDomain R] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (A : Matrix m n R) :
    ∃ d : R, d ≠ 0 ∧ ∃ C : Matrix n m R,
      ∀ (T : Type v) [CommRing T] [Algebra R T], IsUnit (algebraMap R T d) →
      ∀ (N : Type w) [AddCommGroup N] [Module R N] [Module T N] [IsScalarTower R T N]
        (U : Submodule T N) (b : m → N), (∀ i, b i ∈ U) →
        ((∃ y, rows A y = b) ↔ rows (A * C) b = d • b) ∧
        ((∃ y, rows A y = b) → ∃ y, (∀ j, y j ∈ U) ∧ rows A y = b) := by
  obtain ⟨d, hd, C, hc⟩ := clear_inner_inverse K A
  refine ⟨d, hd, C, fun T _ _ hu N _ _ _ _ U b hb ↦ ?_⟩
  have forward : (∃ y, rows A y = b) → rows (A * C) b = d • b := by
    rintro ⟨y, rfl⟩
    exact necessary_rows hc y
  have back := solve_rows (A := A) (C := C) (d := d) (↑hu.unit⁻¹ : T)
    hu.val_inv_mul U b hb
  exact ⟨⟨forward, fun e ↦ (back e).imp fun _ h ↦ h.2⟩, fun e ↦ back (forward e)⟩

end LiftingProblem.BT3
