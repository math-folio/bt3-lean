module

public import LiftingProblem.BT3FilterInput
public import Mathlib.RingTheory.MatrixPolynomialAlgebra
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Jacobson.Radical

/-! # I1. Descending the radical condition along k(t)/k

After clearing denominators, reduce the coefficient polynomial modulo
the Jacobson radical. The highest coefficient of the result is radical,
hence zero. This argument needs neither a splitting field nor infinitely
many points of the ground field. -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Block
open Polynomial Matrix Module
universe u

section
variable {R S : Type*} [Ring R] [Ring S]

theorem radical_of_left_nil {x : R} (h : ∀ y, IsNilpotent (y * x)) :
    x ∈ Ring.jacobson R :=
  Ideal.jacobson_bot (R := R) ▸ Ideal.mem_jacobson_iff.mpr fun y ↦
    let ⟨z,hz⟩ := (h y).isUnit_add_one.exists_left_inv
    ⟨z,Ideal.mem_bot.mpr (sub_eq_zero.mpr (by rw [mul_add,mul_one,← mul_assoc] at hz; exact hz))⟩

theorem radical_coefficients (P : R[X]) (h : ∀ y, IsNilpotent (C y * P)) (i : ℕ) :
    P.coeff i ∈ Ring.jacobson R :=
  let q := Ideal.Quotient.mk (Ring.jacobson R)
  let Q := P.map q
  have hQ (y : R ⧸ Ring.jacobson R) : IsNilpotent (C y * Q) :=
    let ⟨a,ha⟩ := Ideal.Quotient.mk_surjective y
    have eq : (C a * P).map q = C y * Q := by rw [Polynomial.map_mul,Polynomial.map_C,show q a = y from ha]
    eq ▸ (h a).map (mapRingHom q)
  have hz : Q.leadingCoeff ∈ Ring.jacobson (R ⧸ Ring.jacobson R) :=
    radical_of_left_nil fun y ↦
      let ⟨d,hd⟩ := hQ y
      ⟨d,by rw [leadingCoeff,← coeff_C_mul,← coeff_pow_of_natDegree_le (natDegree_C_mul_le y Q),hd,coeff_zero]⟩
  have zero : Q = 0 := leadingCoeff_eq_zero.mp
    (Ideal.mem_bot.mp (Ring.jacobson_quotient_jacobson R ▸ hz))
  Ideal.Quotient.eq_zero_iff_mem.mp
    ((coeff_map q i (p := P)).symm.trans ((congrArg (fun T ↦ T.coeff i) zero).trans (coeff_zero _)))

end

variable {k m : Type u} [Field k] [Fintype m] [DecidableEq m]

theorem polynomial_radical (Z : Subalgebra k (Matrix m m k))
    (P : (Matrix m m k)[X]) (mem : ∀ n, P.coeff n ∈ Z)
    (nil : ∀ y : Z, IsNilpotent (C y.val * P)) (n : ℕ) :
    ∃ y : Z, y ∈ Ring.jacobson Z ∧ y.val = P.coeff n :=
  let f := Z.val.toRingHom
  have lifted : P ∈ lifts f := (lifts_iff_coeff_lifts P).mpr
    fun i ↦ ⟨⟨_,mem i⟩,rfl⟩
  let ⟨Q,e⟩ := lifted
  have eq : Polynomial.map f Q = P := e
  have hn (y : Z) : IsNilpotent (C y * Q) :=
    (IsNilpotent.map_iff (f := mapRingHom f) (Polynomial.map_injective f Subtype.val_injective)).mp
      (show IsNilpotent (Polynomial.map f (C y * Q)) by
        rw [Polynomial.map_mul,Polynomial.map_C,eq]; exact nil y)
  ⟨_,radical_coefficients Q hn n, (coeff_map f n (p := Q)).symm.trans
    (congrArg (fun T ↦ T.coeff n) eq)⟩

/-- The commutant of a family of matrices. -/
def central {A : Type u} (M : A → Matrix m m k) : Subalgebra k (Matrix m m k) :=
  Subalgebra.centralizer k (Set.range M)

theorem mem_central {A : Type u} (M : A → Matrix m m k) (F : Matrix m m k) :
    F ∈ central M ↔ ∀ a, F * M a = M a * F :=
  (Subalgebra.mem_centralizer_iff k).trans
    ⟨fun h a ↦ (h _ (Set.mem_range_self a)).symm,fun h _ ⟨a,e⟩ ↦ e ▸ (h a).symm⟩

omit [DecidableEq m] in
theorem cleared_matrix (F : Matrix m m (RatFunc k)) :
    ∃ (d : RatFunc k) (P : Matrix m m k[X]), d ≠ 0 ∧
      P.map (algebraMap k[X] (RatFunc k)) = d • F :=
  let ⟨s,hs,B,hB⟩ := clear_all (fun _ : PUnit.{u+1} ↦ F)
  ⟨algebraMap k[X] (RatFunc k) s, Matrix.of (B .unit),
    (map_ne_zero_iff _ (IsFractionRing.injective k[X] _)).mpr hs,
    Matrix.ext fun i j ↦ by
      simpa only [RatFunc.aeval_X_left_eq_algebraMap,Matrix.map_apply,Matrix.of_apply,
        Matrix.smul_apply,smul_eq_mul,mul_comm] using hB .unit i j⟩

omit [DecidableEq m] [Fintype m] in
theorem map_const_matrix (L : Matrix m m k) :
    (L.map C).map (algebraMap k[X] (RatFunc k)) = L.map (algebraMap k (RatFunc k)) :=
  Matrix.ext fun _ _ ↦ RatFunc.algebraMap_C _

theorem central_radical_zero {A : Type u} (M : A → Matrix m m k)
    (F : Matrix m m (RatFunc k))
    (comm : ∀ a, F * (M a).map (algebraMap k (RatFunc k)) =
      (M a).map (algebraMap k (RatFunc k)) * F)
    (nil : ∀ y : central M, IsNilpotent (y.val.map (algebraMap k (RatFunc k)) * F))
    (L R : Matrix m m k) (i j : m)
    (zero : ∀ y : central M, y ∈ Ring.jacobson (central M) → (L * y.val * R) i j = 0) :
    (L.map (algebraMap k (RatFunc k)) * F * R.map (algebraMap k (RatFunc k))) i j = 0 :=
  let ⟨d,P,hd,hP⟩ := cleared_matrix F
  let f := (algebraMap k[X] (RatFunc k)).mapMatrix (m := m)
  have inj : Function.Injective f := Matrix.map_injective (IsFractionRing.injective k[X] _)
  have mem (a : A) : matPolyEquiv P * C (M a) = C (M a) * matPolyEquiv P :=
    have e : P * (M a).map C = (M a).map C * P := inj (by
      rw [map_mul,map_mul,RingHom.mapMatrix_apply,
        RingHom.mapMatrix_apply,map_const_matrix,hP,Matrix.smul_mul,comm,Matrix.mul_smul])
    by simpa only [_root_.map_mul,matPolyEquiv_map_C] using congrArg matPolyEquiv e
  have cp (n : ℕ) : (matPolyEquiv P).coeff n ∈ central M :=
    (mem_central M _).mpr fun a ↦ by rw [← coeff_mul_C,mem,coeff_C_mul]
  have np (y : central M) : IsNilpotent (C y.val * matPolyEquiv P) :=
    have he : IsNilpotent (y.val.map C * P) := (IsNilpotent.map_iff inj).mp (by
      rw [map_mul,RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,map_const_matrix,hP,Matrix.mul_smul]
      exact (nil y).smul d)
    by simpa only [_root_.map_mul,matPolyEquiv_map_C] using he.map matPolyEquiv
  have hp : (L.map C * P * R.map C) i j = 0 :=
    AddMonoidAlgebra.ext (Finsupp.ext fun n ↦
      let ⟨y,hy,ey⟩ := polynomial_radical _ _ cp np n
      by rw [← matPolyEquiv_coeff_apply,_root_.map_mul,_root_.map_mul,matPolyEquiv_map_C,
        matPolyEquiv_map_C,coeff_mul_C,coeff_C_mul,← ey,zero y hy,coeff_zero])
  mul_eq_zero.mp (show d * _ = 0 from by
    have e := congrArg (algebraMap k[X] (RatFunc k)) hp
    change ((L.map C * P * R.map C).map (algebraMap k[X] (RatFunc k))) i j = _ at e
    rw [Matrix.map_mul,Matrix.map_mul,map_const_matrix,map_const_matrix,hP,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,_root_.map_zero] at e
    exact e) |>.resolve_left hd

end LiftingProblem.BT3.Block
