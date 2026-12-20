module

public import LiftingProblem.BT3Families
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Passing representation-infinite type to the opposite algebra -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Opposite
open Module LinearMap MulOpposite
universe u
variable (k A X : Type u) [Field k] [Ring A] [Algebra k A] [AddCommGroup X] [Module k X]
  [Module A X] [IsScalarTower k A X]

def right : Aᵐᵒᵖ →+* Module.End k (Dual k X) where
  toFun a := (Algebra.lsmul k k X (A := A) a.unop).dualMap
  map_zero' := LinearMap.ext fun f ↦ LinearMap.ext fun x ↦
    (congrArg f (zero_smul A x)).trans (map_zero f)
  map_one' := LinearMap.ext fun f ↦ LinearMap.ext fun x ↦ congrArg f (one_smul A x)
  map_mul' a b := LinearMap.ext fun f ↦ LinearMap.ext fun x ↦
    congrArg f (mul_smul b.unop a.unop x)
  map_add' a b := LinearMap.ext fun f ↦ LinearMap.ext fun x ↦
    (congrArg f (add_smul a.unop b.unop x)).trans (map_add f _ _)

local instance modDual : Module Aᵐᵒᵖ (Dual k X) := Module.compHom _ (right k A X)

local instance dualTower : IsScalarTower k Aᵐᵒᵖ (Dual k X) :=
  IsScalarTower.of_algebraMap_smul fun c f ↦ LinearMap.ext fun x ↦
    (congrArg f (IsScalarTower.algebraMap_smul A c x)).trans (map_smul f c x)

variable {k A X} {Y : Type u} [AddCommGroup Y] [Module k Y] [Module A Y]
  [IsScalarTower k A Y] [Module.Finite k X] [Module.Finite k Y]

theorem separate {x y : X} (h : ∀ f : Dual k X, f x = f y) : x = y :=
  (evalEquiv k X).injective (LinearMap.ext h)

def transpose (g : Dual k X →ₗ[Aᵐᵒᵖ] Dual k Y) : Y →ₗ[A] X :=
  let t := (evalEquiv k X).symm.toLinearMap.comp
    ((g.restrictScalars k).dualMap.comp (evalEquiv k Y).toLinearMap)
  have e (y : Y) (f : Dual k X) : f (t y) = g f y :=
    LinearMap.congr_fun ((evalEquiv k X).apply_symm_apply _) f
  { toFun := t
    map_add' := map_add t
    map_smul' := fun a y ↦ separate (k := k) fun f ↦
      (e _ _).trans ((congrArg (fun z : Dual k Y ↦ z y) (map_smul g (op a) f)).symm.trans
        (e y (op a • f)).symm) }

theorem pairing (g : Dual k X →ₗ[Aᵐᵒᵖ] Dual k Y) (y : Y) (f : Dual k X) :
    f (transpose g y) = g f y :=
  LinearMap.congr_fun ((evalEquiv k X).apply_symm_apply _) f

theorem trans_inv (p : Dual k X →ₗ[Aᵐᵒᵖ] Dual k Y) (q : Dual k Y →ₗ[Aᵐᵒᵖ] Dual k X)
    (h : ∀ f, q (p f) = f) : (transpose p).comp (transpose q) = LinearMap.id :=
  LinearMap.ext fun x ↦ separate (k := k) fun f ↦
    (pairing p (transpose q x) f).trans
      ((pairing q x (p f)).trans (LinearMap.congr_fun (h f) x))

theorem reflect (e : Dual k X ≃ₗ[Aᵐᵒᵖ] Dual k Y) : Nonempty (X ≃ₗ[A] Y) :=
  ⟨LinearEquiv.ofLinearMap (transpose e.symm.toLinearMap) (transpose e.toLinearMap)
    (trans_inv e.symm.toLinearMap e.toLinearMap e.apply_symm_apply)
    (trans_inv e.toLinearMap e.symm.toLinearMap e.symm_apply_apply)⟩

theorem dual_ind (h : Indecomposable A X) : Indecomposable Aᵐᵒᵖ (Dual k X) := by
  have : Nontrivial X := h.1
  refine ⟨inferInstance,fun P Q hp ↦ ?_⟩
  let e := P.projection Q hp
  let T := transpose e
  have ht : IsIdempotentElem T :=
    LinearMap.ext fun x ↦ separate (k := k) fun f ↦
      (pairing e (T x) f).trans ((pairing e x (e f)).trans
        (LinearMap.congr_fun (LinearMap.congr_fun
          (Submodule.isIdempotentElem_projection hp).eq f) x |>.trans (pairing e x f).symm))
  rcases h.2 _ _ ht.isCompl with hl | hr
  · have hz : T = 0 := LinearMap.range_eq_bot.mp hl
    refine Or.inl (eq_bot_iff.mpr fun f hf ↦ LinearMap.ext fun x ↦ ?_)
    have ex : e f = f := Submodule.projection_apply_left hp ⟨f,hf⟩
    exact (LinearMap.congr_fun ex.symm x).trans ((pairing e x f).symm.trans
      ((congrArg f (LinearMap.congr_fun hz x)).trans (map_zero f)))
  · have hi : Function.Injective T := LinearMap.ker_eq_bot.mp hr
    refine Or.inr (eq_bot_iff.mpr fun f hf ↦ LinearMap.ext fun x ↦ ?_)
    have ex : e f = 0 := Submodule.projection_apply_right hp ⟨f,hf⟩
    exact (congrArg f (hi (show T (T x) = T x from LinearMap.congr_fun ht.eq x)).symm).trans
      ((pairing e x f).trans (LinearMap.congr_fun ex x))

theorem infinite (h : RepInfinite k A) : RepInfinite k Aᵐᵒᵖ :=
  let ⟨X,_,_,_,_,fin,ind,dist⟩ := h
  letI : ∀ i, Module.Finite k (X i) := fin
  ⟨fun i ↦ Dual k (X i),fun _ ↦ inferInstance,fun _ ↦ inferInstance,
    fun _ ↦ modDual _ _ _,fun _ ↦ dualTower _ _ _,fun _ ↦ inferInstance,
    fun i ↦ dual_ind (ind i),fun i j h ⟨e⟩ ↦ dist i j h (reflect e)⟩

end LiftingProblem.BT3.Opposite
