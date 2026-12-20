module
public import LiftingProblem.BT3LastAction
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # A1. A rank argument for affine pencils over an infinite field -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap
universe u
variable {k A B : Type u} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]

open Filter

variable {U V : Type u} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]

theorem pencil_injective [Module.Finite k U] (F G : U →ₗ[k] V) (h : Function.Injective F) :
    ∀ᶠ t : k in cofinite, Function.Injective (F + t • G) := by
  obtain ⟨L,e⟩ := exists_leftInverse_of_injective F (ker_eq_bot.mpr h)
  let T : Module.End k U := L.comp G
  have hinj : Function.Injective (fun t : k ↦ -t⁻¹) := fun _ _ e ↦ inv_injective (neg_injective e)
  have ev : ∀ᶠ t : k in cofinite, ¬ T.HasEigenvalue (-t⁻¹) :=
    hinj.tendsto_cofinite.eventually (show ∀ᶠ s in cofinite, ¬ T.HasEigenvalue s from
      T.finite_hasEigenvalue.compl_mem_cofinite)
  filter_upwards [eventually_cofinite_ne (0 : k),ev] with t ne no
  apply ker_eq_bot.mp
  refine eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot k).mpr (Classical.byContradiction fun nz ↦ no ?_)
  have z : x + t • T x = 0 := by
    have he := congrArg L (mem_ker.mp hx)
    rw [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,map_zero,← comp_apply,e,id_apply] at he
    exact he
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := x)
  refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_,nz⟩
  rw [neg_smul,← smul_neg,← eq_neg_of_add_eq_zero_right z,inv_smul_smul₀ ne]

theorem pencil_rank [Module.Finite k U] (F G : U →ₗ[k] V) :
    ∀ᶠ t : k in cofinite, finrank k (range F) ≤ finrank k (range (F + t • G)) := by
  obtain ⟨s,hs⟩ := exists_rightInverse_of_surjective F.rangeRestrict
    (range_eq_top.mpr F.surjective_rangeRestrict)
  have eq : F.comp s = (range F).subtype :=
    LinearMap.ext fun x ↦ congrArg Subtype.val (LinearMap.congr_fun hs x)
  have hi : Function.Injective (F.comp s) := by rw [eq]; exact Subtype.val_injective
  filter_upwards [pencil_injective _ (G.comp s) hi] with t ht
  have inj : Function.Injective ((F + t • G).comp s) := ht
  exact (finrank_range_of_inj inj).ge.trans (Submodule.finrank_mono (range_comp_le_range _ _))


variable [Module.Finite k U]

theorem pencil_augmented (F G : U →ₗ[k] V) (v : V) :
    ∀ᶠ t : k in cofinite, finrank k (range F ⊔ k ∙ v : Submodule k V) ≤
      finrank k (range (F + t • G) ⊔ k ∙ v : Submodule k V) := by
  have eq (t : k) : F.coprod (toSpanSingleton k V v) + t • G.coprod (0 : k →ₗ[k] V) =
      (F + t • G).coprod (toSpanSingleton k V v) := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.add_apply,LinearMap.smul_apply,coprod_apply,LinearMap.zero_apply,add_zero]
    exact add_right_comm _ _ _
  filter_upwards [pencil_rank (F.coprod (toSpanSingleton k V v)) (G.coprod (0 : k →ₗ[k] V))]
    with t ht
  rwa [eq,range_coprod,range_coprod,range_toSpanSingleton] at ht

theorem pencil_absorb (F G H : U →ₗ[k] V) (v : V) (e : ℕ ↪ k)
    (h : ∀ i j, i ≠ j →
      finrank k (range (F + e i • G + e j • H)) ≤ finrank k (range F) ∧
      v ∈ range (F + e i • G + e j • H)) : v ∈ range F := by
  obtain ⟨i,hi⟩ := (e.injective.tendsto_cofinite.eventually (pencil_augmented F G v)).exists
  obtain ⟨j,hj,nj⟩ := ((e.injective.tendsto_cofinite.eventually
    (pencil_augmented (F + e i • G) H v)).and (eventually_cofinite_ne i)).exists
  obtain ⟨le,mem⟩ := h i j (Ne.symm nj)
  rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr mem)] at hj
  have eq : range F = range F ⊔ k ∙ v := by
    apply le_antisymm le_sup_left
    exact Classical.byContradiction fun bad ↦
      (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge le_sup_left bad)).not_ge
        (hi.trans (hj.trans le))
  exact (Submodule.span_singleton_le_iff_mem _ _).mp (sup_eq_left.mp eq.symm)

theorem pencil_surjective [Module.Finite k V] (F G : U →ₗ[k] V) (h : Function.Surjective F) :
    ∀ᶠ t : k in cofinite, Function.Surjective (F + t • G) :=
  (pencil_rank F G).mono fun _ le ↦ range_eq_top.mp (Classical.byContradiction fun ne ↦ by
    rw [range_eq_top.mpr h,finrank_top] at le
    exact (Submodule.finrank_lt ne).not_ge le)

end LiftingProblem.BT3.FinitePart
