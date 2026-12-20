module

public import LiftingProblem.BT3Filter

/-! # H. Local commutants and extension along k(t)/k -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Parameter
open Matrix Module Block
universe u
variable {k K J m n l r : Type u} [Field k] [Field K] [Algebra k K]
    [Fintype m] [Fintype n] [Fintype l] [Fintype r]
    [DecidableEq m] [DecidableEq n] [DecidableEq l] [DecidableEq r]

open Polynomial

/-- Fitting's local criterion for a finite tuple of matrices. -/
def LocalTuple (M : J → Matrix n n k) : Prop :=
  ∀ F : Matrix n n k, (∀ j, F * M j = M j * F) → ¬ IsUnit F → IsNilpotent F

/-- The criterion including the empty tuple of size zero. -/
def NoProjection (M : J → Matrix n n k) : Prop :=
  ∀ F : Matrix n n k, (∀ j, F * M j = M j * F) → IsIdempotentElem F → F = 0 ∨ F = 1

theorem inv_commutes {F : Matrix n n k} (h : IsUnit F) (a : Matrix n n k)
    (e : F * a = a * F) : (↑h.unit⁻¹ : Matrix n n k) * a = a * (↑h.unit⁻¹ : Matrix n n k) :=
  (Commute.units_inv_right (u := h.unit) (show Commute a (↑h.unit) from e.symm)).symm

theorem residue_domain {M : J → Matrix n n k} (loc : LocalTuple M) :
    NoZeroDivisors (central M ⧸ Ring.jacobson (central M)) :=
  ⟨fun {a b} h ↦
    let Z := central M
    let ⟨x,hx⟩ := Ideal.Quotient.mk_surjective a
    let ⟨y,hy⟩ := Ideal.Quotient.mk_surjective b
    have xy : x * y ∈ Ring.jacobson Z :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [_root_.map_mul,hx,hy,h])
    (em (IsUnit x.val)).elim (fun hu ↦
      let z : Z := ⟨↑hu.unit⁻¹,(mem_central _ _).mpr fun j ↦
        inv_commutes hu (M j) ((mem_central M _).mp x.property j)⟩
      have zx : z * x = 1 := Subtype.ext hu.unit.inv_mul
      Or.inr (hy.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr
        (show y ∈ Ring.jacobson Z from by
          simpa only [← mul_assoc,zx,one_mul] using (Ring.jacobson Z).mul_mem_left z xy))))
      (fun hn ↦
        have hx' : x ∈ Ring.jacobson Z := radical_of_left_nil fun z ↦
          (IsNilpotent.map_iff (f := Z.val) Subtype.val_injective).mp
            (loc _ ((mem_central M _).mp (z*x).property)
              (fun hu ↦ hn (isUnit_of_mul_isUnit_right (x := z.val) hu)))
        Or.inl (hx.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hx')))⟩


section
variable {R : Type*} [Ring R] [IsArtinianRing R]

theorem radical_poly_nil (p : R[X])
    (h : p.map (Ideal.Quotient.mk (Ring.jacobson R)) = 0) : IsNilpotent p :=
  let I := Ring.jacobson R
  have hp (n : ℕ) : p.coeff n ∈ I :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [← coeff_map,h,coeff_zero])
  have hd (d : ℕ) : ∀ n, (p^d).coeff n ∈ I^d :=
    Nat.rec (fun _ ↦ by rw [Submodule.pow_zero,Ideal.one_eq_top]; exact Submodule.mem_top)
      (fun i ih n ↦ by
        rw [pow_succ',coeff_mul,Ideal.IsTwoSided.pow_succ]
        exact Ideal.sum_mem _ fun x _ ↦ Ideal.mul_mem_mul (hp x.1) (ih x.2)) d
  let ⟨d,he⟩ := IsArtinianRing.isNilpotent_jacobson R
  ⟨d,AddMonoidAlgebra.ext (Finsupp.ext fun n ↦
    (Ideal.mem_bot.mp (he.trans Ideal.zero_eq_bot ▸ hd d n)).trans (coeff_zero n).symm)⟩

theorem poly_nil_or_nil [NoZeroDivisors (R ⧸ Ring.jacobson R)]
    {p q : R[X]} (h : p * q = 0) : IsNilpotent p ∨ IsNilpotent q :=
  let f := Ideal.Quotient.mk (Ring.jacobson R)
  have he : p.map f * q.map f = 0 := by rw [← Polynomial.map_mul,h,Polynomial.map_zero]
  (mul_eq_zero.mp he).imp (radical_poly_nil p) (radical_poly_nil q)

end

def evalCentral (M : J → Matrix n n k) : (central M)[X] →+* Matrix n n (RatFunc k) :=
  (algebraMap k[X] (RatFunc k)).mapMatrix.comp
    (matPolyEquiv.symm.toRingHom.comp (mapRingHom (central M).val.toRingHom))

theorem evalCentral_inj (M : J → Matrix n n k) : Function.Injective (evalCentral M) :=
  (Matrix.map_injective (IsFractionRing.injective k[X] (RatFunc k))).comp
    (matPolyEquiv.symm.injective.comp
      (Polynomial.map_injective (central M).val.toRingHom Subtype.val_injective))

theorem central_clear (M : J → Matrix n n k) (F : Matrix n n (RatFunc k))
    (comm : ∀ j, F * (M j).map (algebraMap k (RatFunc k)) =
      (M j).map (algebraMap k (RatFunc k)) * F) :
    ∃ (d : RatFunc k) (p : (central M)[X]), d ≠ 0 ∧ evalCentral M p = d • F :=
  let ⟨d,P,hd,hP⟩ := cleared_matrix F
  let f := (algebraMap k[X] (RatFunc k)).mapMatrix (m := n)
  have inj : Function.Injective f := Matrix.map_injective (IsFractionRing.injective k[X] _)
  have mem (a : J) : matPolyEquiv P * C (M a) = C (M a) * matPolyEquiv P :=
    have e : P * (M a).map C = (M a).map C * P := inj (by
      rw [map_mul,map_mul,RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,
        map_const_matrix,hP,Matrix.smul_mul,comm,Matrix.mul_smul])
    by simpa only [_root_.map_mul,matPolyEquiv_map_C] using congrArg matPolyEquiv e
  have cp (i : ℕ) : (matPolyEquiv P).coeff i ∈ central M :=
    (mem_central M _).mpr fun a ↦ by rw [← coeff_mul_C,mem,coeff_C_mul]
  have liftsP : matPolyEquiv P ∈ lifts (central M).val.toRingHom :=
    (lifts_iff_coeff_lifts _).mpr fun i ↦ ⟨⟨_,cp i⟩,rfl⟩
  let ⟨p,hp⟩ := liftsP
  ⟨d,p,hd,show f (matPolyEquiv.symm (mapRingHom _ p)) = _ from by
    rw [hp,AlgEquiv.symm_apply_apply]; exact hP⟩

theorem LocalTuple.rational {M : J → Matrix n n k} (loc : LocalTuple M) :
    NoProjection (fun j ↦ (M j).map (algebraMap k (RatFunc k))) :=
  letI : IsArtinianRing (central M) := IsArtinianRing.of_finite k _
  letI := residue_domain loc
  fun F comm idem ↦
    let ⟨d,p,hd,hp⟩ := central_clear M F comm
    let ⟨e,q,he,hq⟩ := central_clear M (1-F) (fun j ↦ by
      rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,comm])
    have eq : p * q = 0 := evalCentral_inj M (by
      rw [_root_.map_mul,hp,hq,Matrix.smul_mul,Matrix.mul_smul,
        idem.mul_one_sub_self,smul_zero,smul_zero,_root_.map_zero])
    (poly_nil_or_nil eq).imp
      (fun h ↦ idem.eq_zero_of_isNilpotent (by
        simpa only [hp,inv_smul_smul₀ hd] using (h.map (evalCentral M)).smul d⁻¹))
      (fun h ↦ (sub_eq_zero.mp (idem.one_sub.eq_zero_of_isNilpotent (by
        simpa only [hq,inv_smul_smul₀ he] using (h.map (evalCentral M)).smul e⁻¹))).symm)

end LiftingProblem.BT3.Parameter
