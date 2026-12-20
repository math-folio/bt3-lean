module
public import LiftingProblem.BT3Stationary
public import LiftingProblem.BT3Constant
public import LiftingProblem.BT3Filter
public import Mathlib.FieldTheory.RatFunc.IntermediateField
/-! # H and I1. From an infinite layer to an actual moving family -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Parameter
open Filter Module Matrix MvPolynomial
universe u
variable {k K E A J n m σ : Type u} [Field k] [Field K] [Field E] [Algebra k K]
  [Algebra k E] [Ring A] [Algebra k A] [Fintype J] [Fintype n] [DecidableEq n]

open IntermediateField

theorem rational_not_escapes (b : Basis J k A) (D : A →ₐ[k] Matrix n n K)
    (st : Stationary k A n) {x : σ → K} (h : AlgebraicIndependent k x)
    (ht : IntermediateField.adjoin k (Set.range x) = ⊤) :
    ¬ Escapes k (fun i ↦ D (b i)) :=
  let e := h.aevalEquivField.trans ((equivOfEq ht).trans topEquiv)
  fun he ↦ not_escapes b (e.symm.toAlgHom.mapMatrix.comp D) st (Escapes.descend e.toAlgHom
    (by simpa only [AlgHom.comp_apply,AlgHom.mapMatrix_apply,Matrix.map_map,Function.comp_def,
      AlgEquiv.coe_toAlgHom,AlgEquiv.apply_symm_apply] using! he))

theorem all_rat {T : Type u} [Field T] (V : Subfield (RatFunc T))
    (hx : RatFunc.X ∈ V) (hc : ∀ c, algebraMap T (RatFunc T) c ∈ V) :
    ∀ z, z ∈ V :=
  fun z ↦ IntermediateField.adjoin_induction T (s := {RatFunc.X})
    (motive := fun t _ ↦ t ∈ V) (fun _ e ↦ (Set.mem_singleton_iff.mp e).symm ▸ hx)
    hc (fun _ _ _ _ ↦ V.add_mem) (fun _ _ ↦ V.inv_mem) (fun _ _ _ _ ↦ V.mul_mem)
    (x := z) (by rw [RatFunc.adjoin_X]; exact mem_top)

abbrev Single := ULift.{u} Unit

theorem not_escapes_one (b : Basis J k A) (D : A →ₐ[k] Matrix n n (RatFunc k))
    (st : Stationary k A n) : ¬ Escapes k (fun i ↦ D (b i)) :=
  rational_not_escapes b D st (x := fun _ : Single.{u} ↦ RatFunc.X)
    (algebraicIndependent_unique_type_iff.mpr RatFunc.transcendental_X)
    (by rw [Set.range_const,RatFunc.adjoin_X])

theorem not_escapes_two (b : Basis J k A) (D : A →ₐ[k] Matrix n n (RatFunc (RatFunc k)))
    (st : Stationary k A n) : ¬ Escapes k (fun i ↦ D (b i)) := by
  let x := fun _ : Single.{u} ↦ (RatFunc.X : RatFunc k)
  let y := fun _ : Single.{u} ↦ (RatFunc.X : RatFunc (RatFunc k))
  have hx : AlgebraicIndependent k x :=
    algebraicIndependent_unique_type_iff.mpr RatFunc.transcendental_X
  have hy : AlgebraicIndependent (RatFunc k) y :=
    algebraicIndependent_unique_type_iff.mpr RatFunc.transcendental_X
  let z := Sum.elim y (left k ∘ x)
  have hz : AlgebraicIndependent k z :=
    (hx.map (left k).injective.injOn).sumElim_of_tower
      (fun _ ⟨i,e⟩ ↦ ⟨x i,e⟩) hy
  let W := IntermediateField.adjoin k (Set.range z)
  apply rational_not_escapes b D st hz
  have h (i) : z i ∈ W := subset_adjoin k _ (Set.mem_range_self i)
  refine eq_top_iff.mpr fun t _ ↦ all_rat W.toSubfield (h (.inl default)) ?_ t
  exact all_rat (W.toSubfield.comap (left k).toRingHom) (h (.inr default)) fun c ↦
    (show left k (algebraMap k _ c) ∈ W by rw [AlgHom.commutes]; exact W.algebraMap_mem c)


theorem minimal (b : Basis J k A) (ex : ∃ (m : Type u) (_ : Fintype m)
    (_ : DecidableEq m), ¬ Stationary k A m) :
    ∃ (n : Type u) (_ : Fintype n) (_ : DecidableEq n) (μ : A →ₐ[k] Matrix n n (RatFunc k)),
      (¬ Similar (fun a ↦ (μ a).map (right k)) (fun a ↦ (μ a).map (left k))) ∧
      Block.SmallConstant k A (RatFunc k) (Fintype.card n) ∧
      Block.SmallConstant k A (RatFunc (RatFunc k)) (Fintype.card n) := by
  classical
  let p := fun d ↦ ∃ (m : Type u) (_ : Fintype m) (_ : DecidableEq m),
    Fintype.card m = d ∧ ¬ Stationary k A m
  have e : ∃ d, p d :=
    let ⟨m,_,_,hn⟩ := ex
    ⟨_,m,_,_,rfl,hn⟩
  obtain ⟨n,fn,dn,eq,hn⟩ := Nat.find_spec e
  obtain ⟨μ,hm⟩ := not_forall.mp hn
  have st (m : Type u) [Fintype m] [DecidableEq m] (lt : Fintype.card m < Fintype.card n) :
      Stationary k A m :=
    Classical.byContradiction fun h ↦ Nat.find_min e (lt.trans_eq eq) ⟨m,_,_,rfl,h⟩
  exact ⟨n,fn,dn,μ,hm,
    fun m _ _ lt D ↦ constant_one b D (not_escapes_one b D (st m lt)),
    fun m _ _ lt D ↦ constant_two b D (not_escapes_two b D (st m lt))⟩

end LiftingProblem.BT3.Parameter

namespace LiftingProblem.BT3
open Parameter Module TensorProduct
universe u
variable (k E : Type u) [Field k] [Field E] [Algebra k E] [Algebra.IsSeparable k E]

/-- H and I1 with no hypotheses on the characteristic or cardinality of k. -/
theorem parameterStep : ParameterStep k E := by
  classical
  intro A _ _ _ layer
  let b := Module.Free.chooseBasis k A
  obtain ⟨σ,m,fm,dm,D,he⟩ := rational_family b layer
  obtain ⟨n,fn,dn,μ,hm,h₁,h₂⟩ := minimal b
    ⟨m,fm,dm,fun st ↦ not_escapes b D st he⟩
  exact Block.moving_of_minimal μ (fun F h u ↦ hm ⟨F,u,h⟩) h₁ h₂

theorem general_of_fixed_layer (step : LayerStep E) : General k :=
  general_of_layer step (parameterStep k E)

end LiftingProblem.BT3
