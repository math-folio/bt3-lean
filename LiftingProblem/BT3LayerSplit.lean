module
public import LiftingProblem.BT3LayerSum

/-! # B. A scalar-linear splitting at the radical -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

namespace Subspace
variable {R D V : Type u} [Ring R] [Ring D] [Algebra k R] [Algebra k D]
  [AddCommGroup V] [Module k V]

variable {l : R →ₐ[k] Module.End k V} {d : D →ₐ[k] Module.End k V}
  {P Q : Submodule k V}
def Invariant (l : R →ₐ[k] Module.End k V) (P : Submodule k V) :=
  ∀ r, ∀ x ∈ P, l r x ∈ P

def subAct (a : Invariant l P) : R →ₐ[k] Module.End k P where
  toFun r := (l r).restrict (a r)
  map_one' := LinearMap.ext fun x ↦ Subtype.ext (DFunLike.congr_fun (map_one l) x.val)
  map_zero' := LinearMap.ext fun x ↦ Subtype.ext (DFunLike.congr_fun (map_zero l) x.val)
  map_add' r s := LinearMap.ext fun x ↦ Subtype.ext (DFunLike.congr_fun (map_add l r s) x.val)
  map_mul' r s := LinearMap.ext fun x ↦ Subtype.ext (DFunLike.congr_fun (map_mul l r s) x.val)
  commutes' t := LinearMap.ext fun x ↦ Subtype.ext (DFunLike.congr_fun (l.commutes t) x.val)

theorem proj_left (a : Invariant l P) (h : IsCompl Q P) (r : R) (x : V) :
    Q.projectionOnto P h (l r x) =
      Q.projectionOnto P h (l r (Q.projectionOnto P h x).val) := by
  have e := Submodule.projectionOnto_apply_of_mem_right h (a r _ (Submodule.sub_projection_mem h x))
  rw [map_sub,map_sub,sub_eq_zero] at e
  exact e

def quotAct (a : Invariant l P) (h : IsCompl Q P) : R →ₐ[k] Module.End k Q where
  toFun r := (Q.projectionOnto P h).comp ((l r).comp Q.subtype)
  map_one' := LinearMap.ext fun x ↦ (congrArg (Q.projectionOnto P h)
    (DFunLike.congr_fun (map_one l) x.val)).trans (Submodule.projectionOnto_apply_left h x)
  map_zero' := LinearMap.ext fun x ↦ (congrArg (Q.projectionOnto P h)
    (DFunLike.congr_fun (map_zero l) x.val)).trans (map_zero _)
  map_add' r s := LinearMap.ext fun x ↦ (congrArg (Q.projectionOnto P h)
    (DFunLike.congr_fun (map_add l r s) x.val)).trans (map_add _ _ _)
  map_mul' r s := LinearMap.ext fun x ↦ (congrArg (Q.projectionOnto P h)
    (DFunLike.congr_fun (map_mul l r s) x.val)).trans (proj_left a h r (l s x.val))
  commutes' t := LinearMap.ext fun x ↦ (congrArg (Q.projectionOnto P h)
    (DFunLike.congr_fun (l.commutes t) x.val)).trans ((map_smul (Q.projectionOnto P h) t x.val).trans
      (congrArg (t • ·) (Submodule.projectionOnto_apply_left h x)))

theorem sub_commute (a : Invariant l P) (b : Invariant d P)
    (e : ∀ r s, Commute (l r) (d s)) (r : R) (s : D) :
    Commute (subAct a r) (subAct b s) :=
  LinearMap.ext fun x ↦ Subtype.ext (DFunLike.congr_fun (e r s).eq x.val)

theorem quot_commute (a : Invariant l P) (b : Invariant d P) (h : IsCompl Q P)
    (e : ∀ r s, Commute (l r) (d s)) (r : R) (s : D) :
    Commute (quotAct a h r) (quotAct b h s) :=
  LinearMap.ext fun x ↦ (proj_left a h r (d s x.val)).symm.trans
    ((congrArg (Q.projectionOnto P h) (DFunLike.congr_fun (e r s).eq x.val)).trans
      (proj_left b h s (l r x.val)))

theorem Test.split (a : Invariant l P) (b : Invariant d P) (u : Invariant d Q)
    (h : IsCompl Q P) {n v w : ℕ} (p : Test (subAct a) (subAct b) n v)
    (q : Test (quotAct a h) (quotAct b h) n w) : Test l d n (v+w) :=
  Test.add (l₁ := subAct a) (d₁ := subAct b) (l₂ := quotAct a h) (d₂ := quotAct b h)
    ⟨P.subtype,P.projectionOnto Q h.symm,
    fun r x ↦ Submodule.projectionOnto_apply_of_mem_left h.symm (a r _ x.property),
    fun s x ↦ Submodule.projectionOnto_apply_of_mem_left h.symm (b s _ x.property)⟩
    ⟨Q.subtype,Q.projectionOnto P h,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩
    (fun s y ↦ Submodule.projectionOnto_apply_of_mem_right h.symm (u s _ y.property))
    (fun s x ↦ Submodule.projectionOnto_apply_of_mem_right h (b s _ x.property)) p q


theorem invariant_complement (f : IsField D) (b : Invariant d P) :
    ∃ Q : Submodule k V, Invariant d Q ∧ IsCompl Q P := by
  let := f.toField
  let : Module D V := Module.compHom V d.toRingHom
  let : IsScalarTower k D V := IsScalarTower.of_algebraMap_smul fun t x ↦
    DFunLike.congr_fun (d.commutes t) x
  let W : Submodule D V :=
    { carrier := P, zero_mem' := P.zero_mem, add_mem' := P.add_mem,
      smul_mem' := fun s {_} h ↦ b s _ h }
  obtain ⟨Y,h⟩ := W.exists_isCompl
  exact ⟨Y.restrictScalars k,fun s _ a ↦ Y.smul_mem s a,
    (Submodule.isCompl_restrictScalars_iff k).mpr h.symm⟩

theorem radical_space [Module.Finite k V] [Nontrivial V]
    (e : ∀ r s, Commute (l r) (d s)) :
    ∃ P : Submodule k V, P ≠ ⊤ ∧ Invariant l P ∧ Invariant d P ∧
      (∀ r ∈ Ring.jacobson R, ∀ x, l r x ∈ P) ∧
      (P = ⊥ ↔ ∀ r ∈ Ring.jacobson R, l r = 0) := by
  let : Module R V := Module.compHom V l.toRingHom
  let : IsScalarTower k R V := IsScalarTower.of_algebraMap_smul fun t x ↦
    DFunLike.congr_fun (l.commutes t) x
  let : Module.Finite R V := Module.Finite.of_restrictScalars_finite k R V
  let P := Ring.jacobson R • (⊤ : Submodule R V)
  have g (r) (m : r ∈ Ring.jacobson R) (x : V) : l r x ∈ P :=
    Submodule.smul_mem_smul m (Submodule.mem_top : x ∈ (⊤ : Submodule R V))
  have a : P ≠ ⊤ := (Submodule.FG.jacobson_smul_lt top_ne_bot Module.Finite.fg_top).ne
  refine ⟨P.restrictScalars k,mt (Submodule.restrictScalars_eq_top_iff k R V).mp a,
    fun r _ h ↦ P.smul_mem r h,?_,g,?_,?_⟩
  · intro s x m
    exact Submodule.smul_induction_on (p := fun y ↦ d s y ∈ P) (show x ∈ P from m)
      (fun r h y _ ↦ (show d s (l r y) = l r (d s y) from
        DFunLike.congr_fun (e r s).eq.symm y).symm ▸ g r h (d s y))
      (fun x y i j ↦ (map_add (d s) x y).symm ▸ P.add_mem i j)
  · exact fun z r h ↦ LinearMap.ext fun x ↦ (Submodule.mem_bot k).mp
      (z ▸ (show l r x ∈ P.restrictScalars k from g r h x))
  · intro z
    exact eq_bot_iff.mpr fun x m ↦ (Submodule.mem_bot k).mpr
      (Submodule.smul_induction_on (p := fun y ↦ y = 0) (show x ∈ P from m)
        (fun r h y _ ↦ DFunLike.congr_fun (z r h) y)
        (fun _ _ i j ↦ by rw [i,j,add_zero]))

end Subspace
end LiftingProblem.BT3.FinitePart
