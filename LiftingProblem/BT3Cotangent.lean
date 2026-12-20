module

public import LiftingProblem.BT3Triple
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.Tactic.Ring

/-! # The sharp BT3 count at a rational point of tangent dimension at least three -/

@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Triple

open LinearMap Module
universe u
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

theorem project_three (V : Type u) [AddCommGroup V] [Module k V] (h : 3 ≤ finrank k V) :
    ∃ p : V →ₗ[k] (k × k × k), Function.Surjective p :=
  have hm : finrank k (k × k × k) ≤ finrank k V := by
    simpa only [finrank_prod, finrank_self] using h
  let ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hm
  let F := Finsupp.linearCombination k v
  let ⟨G, hg⟩ := F.exists_leftInverse_of_injective (ker_eq_bot.mpr hv)
  let e := (finBasis k (k × k × k)).repr
  ⟨e.symm.toLinearMap.comp G, fun x ↦ ⟨F (e x),
    (congrArg e.symm (LinearMap.congr_fun hg (e x))).trans (e.symm_apply_apply x)⟩⟩

variable (ε : A →ₐ[k] k)

def center (a : A) : RingHom.ker ε :=
  ⟨a - algebraMap k A (ε a), RingHom.mem_ker.mpr (by simp)⟩

def tangent (a : A) : (RingHom.ker ε).Cotangent :=
  (RingHom.ker ε).toCotangent (center ε a)

theorem tangent_add (x y : A) : tangent ε (x+y) = tangent ε x + tangent ε y :=
  have hc : center ε (x+y) = center ε x + center ε y :=
    Subtype.ext (by simp [center, add_sub_add_comm])
  (congrArg (RingHom.ker ε).toCotangent hc).trans (map_add _ _ _)

theorem tangent_mul (x y : A) :
    tangent ε (x*y) = ε x • tangent ε y + ε y • tangent ε x :=
  have eq : (center ε (x*y) : A) - ↑(ε x • center ε y + ε y • center ε x) =
      (center ε x : A) * (center ε y : A) := by
    simp [center, Algebra.smul_def]
    ring
  have he := (RingHom.ker ε).toCotangent_eq.mpr
    (show (center ε (x*y) : A) - ↑(ε x • center ε y + ε y • center ε x) ∈ (RingHom.ker ε)^2 from
      eq.symm ▸ (pow_two (RingHom.ker ε)).symm ▸ Ideal.mul_mem_mul (center ε x).property (center ε y).property)
  he.trans ((map_add _ _ _).trans (congrArg₂ (· + ·)
    (LinearMap.map_smul_of_tower _ _ _) (LinearMap.map_smul_of_tower _ _ _)))

theorem tangent_const (r : k) : tangent ε (algebraMap k A r) = 0 :=
  (RingHom.ker ε).toCotangent_eq_zero _ |>.mpr (by simp [center])

variable (p : (RingHom.ker ε).Cotangent →ₗ[k] (k × k × k))

def quotient : A →ₐ[k] Sq k where
  toFun x := ⟨ε x, p (tangent ε x)⟩
  map_zero' := TrivSqZeroExt.ext (ε.map_zero) (show p (tangent ε 0) = 0 from
    (congrArg p ((congrArg (tangent ε) (map_zero (algebraMap k A))).symm.trans
      (tangent_const ε 0))).trans p.map_zero)
  map_one' := TrivSqZeroExt.ext (ε.map_one) (show p (tangent ε 1) = 0 from
    (congrArg p ((congrArg (tangent ε) (map_one (algebraMap k A))).symm.trans
      (tangent_const ε 1))).trans p.map_zero)
  map_add' x y := TrivSqZeroExt.ext (ε.map_add x y)
    ((congrArg p (tangent_add ε x y)).trans (p.map_add _ _))
  map_mul' x y := TrivSqZeroExt.ext (ε.map_mul x y)
    (show p (tangent ε (x*y)) = ε x • p (tangent ε y) +
      MulOpposite.op (ε y) • p (tangent ε x) from by
        rw [tangent_mul, map_add, map_smul, map_smul, IsCentralScalar.op_smul_eq_smul])
  commutes' r := TrivSqZeroExt.ext (ε.commutes r)
    ((congrArg p (tangent_const ε r)).trans p.map_zero)

theorem quotient_surjective (hp : Function.Surjective p) : Function.Surjective (quotient ε p) :=
  fun z ↦
    let ⟨w, hw⟩ := hp z.snd
    let ⟨a, ha⟩ := (RingHom.ker ε).toCotangent_surjective w
    have hz : ε a = 0 := RingHom.mem_ker.mp a.property
    have hc : center ε a = a := Subtype.ext (by simp [center, hz])
    have ht : tangent ε (algebraMap k A z.fst + a) = w :=
      (tangent_add ε _ _).trans ((congrArg₂ (· + ·) (tangent_const ε z.fst)
        ((congrArg (RingHom.ker ε).toCotangent hc).trans ha)).trans (zero_add w))
    ⟨algebraMap k A z.fst + a, TrivSqZeroExt.ext
      (show ε (algebraMap k A z.fst + a) = z.fst from by simp [hz])
      ((congrArg p ht).trans hw)⟩

/-- A rational point with at least three independent tangent directions suffices.
Locality, perfectness of the field and a prior assumption of infinite type are unnecessary. -/
theorem maximum_of_tangent [Module.Finite k A] (h : 3 ≤ finrank k (RingHom.ker ε).Cotangent)
    (ι : Type u) [Infinite ι] : Maximum k A ι :=
  let ⟨π, hp⟩ := project_three _ h
  maximum_of_quotient (quotient ε π) (quotient_surjective ε π hp) ι

end LiftingProblem.BT3.Triple
