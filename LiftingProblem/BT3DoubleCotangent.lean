module

public import LiftingProblem.BT3Double
public import LiftingProblem.BT3Cotangent
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.Tactic.Ring

/-! # The sharp BT3 count at a rational point of tangent dimension at least two -/

@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Double

open LinearMap Module
universe u
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

theorem project_two (V : Type u) [AddCommGroup V] [Module k V] (h : 2 ≤ finrank k V) :
    ∃ p : V →ₗ[k] (k × k), Function.Surjective p :=
  have hm : finrank k (k × k) ≤ finrank k V := by
    simpa only [finrank_prod, finrank_self] using h
  let ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hm
  let F := Finsupp.linearCombination k v
  let ⟨G, hg⟩ := F.exists_leftInverse_of_injective (ker_eq_bot.mpr hv)
  let e := (finBasis k (k × k)).repr
  ⟨e.symm.toLinearMap.comp G, fun x ↦ ⟨F (e x),
    (congrArg e.symm (LinearMap.congr_fun hg (e x))).trans (e.symm_apply_apply x)⟩⟩

variable (ε : A →ₐ[k] k)

open Triple (tangent center tangent_const tangent_add tangent_mul)

variable (p : (RingHom.ker ε).Cotangent →ₗ[k] (k × k))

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

/-- A rational point with at least two independent tangent directions suffices.
Locality, perfectness of the field and a prior assumption of infinite type are unnecessary. -/
theorem maximum_of_tangent [Module.Finite k A] (h : 2 ≤ finrank k (RingHom.ker ε).Cotangent)
    (ι : Type u) [Infinite ι] : Triple.Maximum k A ι :=
  let ⟨π, hp⟩ := project_two _ h
  maximum_of_quotient (quotient ε π) (quotient_surjective ε π hp) ι

theorem finite_sq (k : Type u) [Field k] : Module.Finite k (Sq k) :=
  let e : (k × (k × k)) ≃ₗ[k] Sq k :=
    { toFun := fun x ↦ ⟨x.1,x.2⟩
      invFun := fun x ↦ (x.fst,x.snd)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  Module.Finite.equiv e

theorem maximum_sq (k ι : Type u) [Field k] [Infinite ι] : Triple.Maximum k (Sq k) ι :=
  letI := finite_sq k
  maximum_of_quotient (AlgHom.id k (Sq k)) Function.surjective_id ι

end LiftingProblem.BT3.Double
