module

public import LiftingProblem.BT3Trace
public import Mathlib.Algebra.MvPolynomial.Funext

/-! # Isomorphism over any extension of an infinite field descends -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Parameter
open Module Matrix MvPolynomial
universe u
variable {K E n J : Type u} [Field K] [Field E] [Fintype n] [DecidableEq n]

def Similar (D C : J → Matrix n n K) : Prop :=
  ∃ F : Matrix n n K, IsUnit F ∧ ∀ i, F * D i = C i * F

theorem project_unit [Algebra K E] [Infinite K] (F : Matrix n n E) (hu : IsUnit F) :
    ∃ f : Dual K E, IsUnit (F.map f) := by
  let b := Module.Free.chooseBasis K E
  let π := b.constr K (fun i ↦ (X i : MvPolynomial _ K))
  have he : (aeval (R := K) b).toLinearMap.comp π = LinearMap.id :=
    b.ext fun i ↦ by rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,
      show π (b i) = X i from b.constr_basis _ _ _,aeval_X,LinearMap.id_apply]
  have recover : (F.map π).map (aeval (R := K) b) = F := Matrix.ext fun _ _ ↦
    LinearMap.congr_fun he _
  let p := (F.map π).det
  have hn : p ≠ 0 := fun e ↦
    ((isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)))
      (by rw [← recover,← AlgHom.mapMatrix_apply,← AlgHom.map_det,show (F.map π).det = 0 from e,map_zero])
  have ex : ∃ x : Module.Free.ChooseBasisIndex K E → K, eval x p ≠ 0 :=
    Classical.byContradiction fun h ↦ hn (MvPolynomial.funext fun x ↦
      (show eval x p = 0 from Classical.byContradiction fun e ↦ h ⟨x,e⟩).trans
        (map_zero _).symm)
  obtain ⟨x,hx⟩ := ex
  refine ⟨(aeval (R := K) x).toLinearMap.comp π, (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr ?_)⟩
  change ((F.map π).map (aeval (R := K) x)).det ≠ 0
  rw [← AlgHom.mapMatrix_apply,← AlgHom.map_det,aeval_eq_eval]
  exact hx

theorem Similar.descend [Infinite K] (f : K →+* E) {D C : J → Matrix n n K}
    (h : Similar (fun i ↦ (D i).map f) (fun i ↦ (C i).map f)) : Similar D C :=
  letI := f.toAlgebra
  let ⟨F,hu,hF⟩ := h
  let ⟨g,hg⟩ := project_unit (K := K) F hu
  ⟨_,hg,fun i ↦ (Block.coeff_right F (D i) g).symm.trans
    ((congrArg (fun M : Matrix n n E ↦ M.map g) (hF i)).trans (Block.coeff_left (C i) F g))⟩

theorem Similar.symm {D C : J → Matrix n n K} (h : Similar D C) : Similar C D :=
  let ⟨F,⟨u,e⟩,hf⟩ := h
  ⟨↑u⁻¹,u⁻¹.isUnit,fun j ↦ by
    have he := hf j
    rw [← e] at he
    exact (show (↑u⁻¹ : Matrix n n K) * C j =
      ↑u⁻¹ * (C j * u) * ↑u⁻¹ from by simp [mul_assoc]).trans
        (by rw [← he,← mul_assoc,Units.inv_mul,one_mul])⟩

variable {α : Type u} {U : Ultrafilter α}

theorem similar_eventually {M N : α → J → Matrix n n K}
    (h : ∀ᶠ a in U.toFilter, Similar (M a) (N a)) :
    Similar (fun j ↦ mat U.toFilter (fun a ↦ M a j))
            (fun j ↦ mat U.toFilter (fun a ↦ N a j)) := by
  classical
  have ex (a : α) : ∃ F : (Matrix n n K)ˣ, Similar (M a) (N a) →
      ∀ j, F.val * M a j = N a j * F.val :=
    if e : Similar (M a) (N a) then
      let ⟨_,⟨u,hu⟩,hh⟩ := e
      ⟨u,fun _ ↦ hu.symm ▸ hh⟩
    else ⟨1,fun h ↦ (e h).elim⟩
  choose f hf using ex
  let l := U.toFilter
  have prod (g z : α → (Matrix n n K)ˣ) (he : ∀ a, g a * z a = 1) :
      mat l (fun a ↦ (g a).val) * mat l (fun a ↦ (z a).val) = 1 :=
    (mat_mul l _ _).symm.trans (((mat_eq l).mpr (Filter.Eventually.of_forall
      fun a ↦ congrArg Units.val (he a))).trans (mat_one l))
  exact ⟨mat l (fun a ↦ (f a).val),
    ⟨⟨_,mat l (fun a ↦ ((f a)⁻¹).val),prod f (fun a ↦ (f a)⁻¹) (fun _ ↦ mul_inv_cancel _),
      prod (fun a ↦ (f a)⁻¹) f (fun _ ↦ inv_mul_cancel _)⟩,rfl⟩,
    fun j ↦ (mat_mul l _ _).symm.trans (((mat_eq l).mpr
      (h.mono fun a ha ↦ hf a ha j)).trans (mat_mul l _ _))⟩

end LiftingProblem.BT3.Parameter
