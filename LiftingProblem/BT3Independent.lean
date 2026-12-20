module
public import LiftingProblem.BT3Substitution
/-! # Two independent copies of a rational field -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Parameter
open Filter Module Matrix MvPolynomial
universe u
variable {k K E A J n m σ : Type u} [Field k] [Field K] [Field E] [Algebra k K]
  [Algebra k E] [Ring A] [Algebra k A] [Fintype J] [Fintype n] [DecidableEq n]

abbrev Double (k σ : Type u) [Field k] := RationalField (RationalField k σ) σ

abbrev base (k σ : Type u) [Field k] : RationalField k σ →ₐ[k] Double k σ :=
  IsScalarTower.toAlgHom k (RationalField k σ) (Double k σ)

def other (k σ : Type u) [Field k] : RationalField k σ →+* Double k σ :=
  IsFractionRing.lift (g := (algebraMap (MvPolynomial σ (RationalField k σ)) (Double k σ)).comp
    (MvPolynomial.map (algebraMap k (RationalField k σ))))
    ((IsFractionRing.injective _ _).comp (MvPolynomial.map_injective _ (algebraMap k (RationalField k σ)).injective))

theorem other_poly (p : MvPolynomial σ k) :
    other k σ (algebraMap _ (RationalField k σ) p) =
      algebraMap _ (Double k σ) (MvPolynomial.map (algebraMap k (RationalField k σ)) p) := by
  unfold other
  rw [IsFractionRing.lift_algebraMap,RingHom.comp_apply]

theorem base_const (t : RationalField k σ) :
    base k σ t = algebraMap (MvPolynomial σ (RationalField k σ)) (Double k σ) (C t) :=
  IsScalarTower.algebraMap_apply (RationalField k σ) (MvPolynomial σ (RationalField k σ)) _ t

theorem variable_const (c : k) :
    algebraMap k (RationalField k σ) c = algebraMap (MvPolynomial σ k) _ (C c) :=
  IsScalarTower.algebraMap_apply k (MvPolynomial σ k) _ c

theorem other_const (c : k) :
    other k σ (algebraMap k (RationalField k σ) c) = algebraMap k (Double k σ) c := by
  rw [variable_const,other_poly,map_C,← base_const,AlgHom.commutes]

theorem eval_injective (y : RationalField k σ →ₐ[k] E) (x : σ → E)
    (h : AlgebraicIndependent k (Sum.elim x (fun i ↦ y (variableAt k i)))) :
    Function.Injective (eval₂Hom y.toRingHom x) := by
  obtain ⟨hy,hx⟩ := AlgebraicIndependent.sumElim_iff.mp h
  let g := fun i ↦ y (variableAt k i)
  let P := IntermediateField.adjoin k (Set.range g)
  have hi : AlgebraicIndependent P x := IntermediateField.algebraicIndependent_adjoin_iff.mpr hx
  let e := hy.aevalEquivField
  have eq : (algebraMap P E).comp e.toAlgHom.toRingHom = y.toRingHom := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial σ k))
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,← show algebraMap k (RationalField k σ) c =
        algebraMap (MvPolynomial σ k) _ (C c) from variable_const c,AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom,AlgHom.commutes]
      exact (IsScalarTower.algebraMap_apply k P E c).symm
    · intro i
      change (e (variableAt k i) : E) = g i
      exact (hy.aevalEquivField_apply_coe _).trans (substitute_var hy i)
  have hf : eval₂Hom y.toRingHom x = (aeval (R := P) x).toRingHom.comp
      (MvPolynomial.map e.toAlgHom.toRingHom) :=
    RingHom.ext fun p ↦ by
      rw [RingHom.comp_apply,← eq,← eval₂Hom_map_hom]
      rfl
  rw [hf]
  exact (algebraicIndependent_iff_injective_aeval.mp hi).comp (MvPolynomial.map_injective _ e.injective)


theorem lift_pair (x y : RationalField k σ →ₐ[k] E)
    (h : AlgebraicIndependent k (Sum.elim (fun i ↦ x (variableAt k i)) (fun i ↦ y (variableAt k i)))) :
    ∃ r : Double k σ →+* E, (∀ t, r (other k σ t) = x t) ∧ (∀ t, r (base k σ t) = y t) := by
  let r : Double k σ →+* E := IsFractionRing.lift (eval_injective y _ h)
  have hr (p : MvPolynomial σ (RationalField k σ)) :
      r (algebraMap _ _ p) = eval₂Hom y.toRingHom (fun i ↦ x (variableAt k i)) p :=
    IsFractionRing.lift_algebraMap _ p
  have hb (t : RationalField k σ) : r (base k σ t) = y t := by
    rw [base_const,hr,eval₂Hom_C]
    rfl
  have he : r.comp (other k σ) = x.toRingHom := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial σ k))
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,← variable_const,other_const,AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom,AlgHom.commutes]
      exact ((congrArg r ((base k σ).commutes c).symm).trans
        (hb (algebraMap k _ c))).trans (y.commutes c)
    · intro i
      rw [RingHom.comp_apply,RingHom.comp_apply,other_poly,hr,map_X]
      exact eval₂_X _ _ _
  exact ⟨r,fun t ↦ DFunLike.congr_fun he t,hb⟩

theorem two_copies [Infinite (Double k σ)] (b : Basis J k A)
    (D : A →ₐ[k] Matrix n n (RationalField k σ)) (h : Stationary k A n) :
    Similar (fun a ↦ (D a).map (other k σ)) (fun a ↦ (D a).map (base k σ)) := by
  obtain ⟨U,z,hz⟩ := pair_germs k σ
  obtain ⟨r,hx,hy⟩ := lift_pair ((push U.toFilter (left k)).comp z)
    ((push U.toFilter (right k)).comp z) hz
  apply Similar.descend r
  simp only [Matrix.map_map, Function.comp_def, hx, hy]
  exact (stationary_germ b h (z.mapMatrix.comp D)).symm

end LiftingProblem.BT3.Parameter
