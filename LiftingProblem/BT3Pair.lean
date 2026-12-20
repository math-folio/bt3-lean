module
public import LiftingProblem.BT3Dickson

/-! # A1. The two ends and their integral pairing -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

structure Obj (k A : Type u) [Field k] [Ring A] [Algebra k A] where
  V : Type u
  [add : AddCommGroup V]
  [scal : Module k V]
  [modA : Module A V]
  [tower : IsScalarTower k A V]
  [fin : Module.Finite k V]

attribute [instance] Obj.add Obj.scal Obj.modA Obj.tower Obj.fin

namespace Obj
variable (X Y Z T : Obj k A)

def sum : Obj k A where V := X.V × Y.V

abbrev dim := finrank k X.V
abbrev hom := finrank k (X.V →ₗ[A] Y.V)
abbrev der := finrank k (cycles k A X.V Y.V)

instance finiteHom : Module.Finite k (X.V →ₗ[A] Y.V) :=
  Module.Finite.of_injective (LinearMap.restrictScalarsₗ k A X.V Y.V k)
    (LinearMap.restrictScalars_injective k)

theorem dim_sum : (X.sum Y).dim = X.dim + Y.dim := finrank_prod

theorem hom_left : (X.sum Y).hom Z = X.hom Z + Y.hom Z :=
  (LinearMap.coprodEquiv (M := X.V) (M₂ := Y.V) (M₃ := Z.V) (R := A) k).finrank_eq.symm.trans
    finrank_prod

theorem hom_right : Z.hom (X.sum Y) = Z.hom X + Z.hom Y :=
  (LinearMap.prodEquiv (M := Z.V) (M₂ := X.V) (M₃ := Y.V) (R := A) k).finrank_eq.symm.trans
    finrank_prod

def pull (p : Y.V →ₗ[A] X.V) (f : cycles k A X.V Z.V) : cycles k A Y.V Z.V :=
  ⟨(LinearMap.lcomp k Z.V (p.restrictScalars k)).comp f.val,
    fun a b y ↦ by
      change f.val (a*b) (p y) = a • f.val b (p y) + f.val a (p (b • y))
      rw [map_smul,f.property]⟩

def push (q : Z.V →ₗ[A] T.V) (f : cycles k A X.V Z.V) : cycles k A X.V T.V :=
  ⟨(LinearMap.llcomp k X.V Z.V T.V (q.restrictScalars k)).comp f.val,
    fun a b x ↦ by
      change q (f.val (a*b) x) = a • q (f.val b x) + q (f.val a (b • x))
      rw [f.property,map_add,map_smul]⟩

def leftEquiv : cycles k A (X.sum Y).V Z.V ≃ₗ[k]
    (cycles k A X.V Z.V × cycles k A Y.V Z.V) where
  toFun f := (pull (X.sum Y) X Z (LinearMap.inl _ _ _) f,
    pull (X.sum Y) Y Z (LinearMap.inr _ _ _) f)
  invFun g := pull X (X.sum Y) Z (LinearMap.fst _ _ _) g.1 +
    pull Y (X.sum Y) Z (LinearMap.snd _ _ _) g.2
  left_inv f := Subtype.ext (LinearMap.ext fun a ↦ LinearMap.ext fun z ↦
    (map_add (f.val a) (z.1,0) (0,z.2)).symm.trans
      (congrArg (f.val a) (Prod.ext (add_zero _) (zero_add _))))
  right_inv g := Prod.ext
    (Subtype.ext (LinearMap.ext fun a ↦ LinearMap.ext fun x ↦
      show g.1.val a x + g.2.val a 0 = _ by rw [map_zero,add_zero]))
    (Subtype.ext (LinearMap.ext fun a ↦ LinearMap.ext fun y ↦
      show g.1.val a 0 + g.2.val a y = _ by rw [map_zero,zero_add]))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


def rightEquiv : cycles k A Z.V (X.sum Y).V ≃ₗ[k]
    (cycles k A Z.V X.V × cycles k A Z.V Y.V) where
  toFun f := (push Z (X.sum Y) X (LinearMap.fst _ _ _) f,
    push Z (X.sum Y) Y (LinearMap.snd _ _ _) f)
  invFun g := push Z X (X.sum Y) (LinearMap.inl _ _ _) g.1 +
    push Z Y (X.sum Y) (LinearMap.inr _ _ _) g.2
  left_inv _ := Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦
    Prod.ext (add_zero _) (zero_add _))
  right_inv _ := Prod.ext
    (Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ add_zero _))
    (Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ zero_add _))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def move (e : X.V ≃ₗ[A] Y.V) (d : Z.V ≃ₗ[A] T.V) :
    cycles k A X.V Z.V ≃ₗ[k] cycles k A Y.V T.V where
  toFun f := push Y Z T d.toLinearMap (pull X Y Z e.symm.toLinearMap f)
  invFun f := push X T Z d.symm.toLinearMap (pull Y X T e.toLinearMap f)
  left_inv f := Subtype.ext (LinearMap.ext fun a ↦ LinearMap.ext fun x ↦
    show d.symm (d (f.val a (e.symm (e x)))) = _ by rw [e.symm_apply_apply,d.symm_apply_apply])
  right_inv f := Subtype.ext (LinearMap.ext fun a ↦ LinearMap.ext fun x ↦
    show d (d.symm (f.val a (e (e.symm x)))) = _ by rw [e.apply_symm_apply,d.apply_symm_apply])
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ map_add d _ _)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ map_smul (d.restrictScalars k) _ _)

theorem hom_eq (e : X.V ≃ₗ[A] Y.V) (d : Z.V ≃ₗ[A] T.V) : X.hom Z = Y.hom T :=
  let φ : (X.V →ₗ[A] Z.V) ≃ₗ[k] (Y.V →ₗ[A] T.V) := {
    toFun := fun f ↦ d.toLinearMap.comp (f.comp e.symm.toLinearMap)
    invFun := fun f ↦ d.symm.toLinearMap.comp (f.comp e.toLinearMap)
    left_inv := fun f ↦ LinearMap.ext fun x ↦ by
      change d.symm (d (f (e.symm (e x)))) = _
      rw [e.symm_apply_apply,d.symm_apply_apply]
    right_inv := fun f ↦ LinearMap.ext fun y ↦ by
      change d (d.symm (f (e (e.symm y)))) = _
      rw [e.apply_symm_apply,d.apply_symm_apply]
    map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ map_add d _ _
    map_smul' := fun c _ ↦ LinearMap.ext fun _ ↦ map_smul (d.restrictScalars k) c _ }
  φ.finrank_eq

variable [Module.Finite k A]
theorem prod_dim {V W : Type u} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
    [Module.Finite k V] [Module.Finite k W] :
    finrank k (V × W) = finrank k V + finrank k W := finrank_prod

theorem der_left : (X.sum Y).der Z = X.der Z + Y.der Z :=
  by unfold der; rw [(leftEquiv X Y Z).finrank_eq]
     exact prod_dim (k := k) (V := cycles k A X.V Z.V) (W := cycles k A Y.V Z.V)

theorem der_right : Z.der (X.sum Y) = Z.der X + Z.der Y :=
  by unfold der; rw [(rightEquiv X Y Z).finrank_eq]
     exact prod_dim (k := k) (V := cycles k A Z.V X.V) (W := cycles k A Z.V Y.V)

end Obj

structure Ends (k A : Type u) [Field k] [Ring A] [Algebra k A] where
  X : Obj k A
  Y : Obj k A

namespace Ends
variable (P Q R : Ends k A)
def sum : Ends k A := ⟨P.X.sum Q.X,P.Y.sum Q.Y⟩
def size := P.X.dim + P.Y.dim
def pairing : ℤ := (P.X.hom Q.X : ℤ) + (P.Y.hom Q.Y + (P.X.dim : ℤ) * Q.Y.dim) - P.X.der Q.Y
def Iso : Prop := Nonempty (P.X.V ≃ₗ[A] Q.X.V) ∧ Nonempty (P.Y.V ≃ₗ[A] Q.Y.V)

theorem size_sum : (P.sum Q).size = P.size + Q.size := by
  simp only [size,sum,Obj.dim_sum]
  omega

theorem pairing_left [Module.Finite k A] :
    (P.sum Q).pairing R = P.pairing R + Q.pairing R := by
  simp only [pairing,sum,Obj.hom_left,Obj.dim_sum,Obj.der_left,Nat.cast_add,add_mul]
  omega

theorem pairing_right [Module.Finite k A] :
    R.pairing (P.sum Q) = R.pairing P + R.pairing Q := by
  simp only [pairing,sum,Obj.hom_right,Obj.dim_sum,Obj.der_right,Nat.cast_add,mul_add]
  omega


variable {P Q R} {T : Ends k A}

theorem Iso.size_eq (h : Iso P Q) : P.size = Q.size :=
  let ⟨⟨x⟩,⟨y⟩⟩ := h
  congrArg₂ (· + ·) ((x.restrictScalars k).finrank_eq) ((y.restrictScalars k).finrank_eq)

theorem Iso.pairing_eq (h : Iso P Q) (g : Iso R T) : P.pairing R = Q.pairing T := by
  obtain ⟨⟨x⟩,⟨y⟩⟩ := h
  obtain ⟨⟨u⟩,⟨v⟩⟩ := g
  unfold pairing
  rw [Obj.hom_eq _ Q.X _ T.X x u,Obj.hom_eq _ Q.Y _ T.Y y v,
    show P.X.dim = Q.X.dim from (x.restrictScalars k).finrank_eq,
    show R.Y.dim = T.Y.dim from (v.restrictScalars k).finrank_eq,
    show P.X.der R.Y = Q.X.der T.Y from (Obj.move P.X Q.X R.Y T.Y x v).finrank_eq]

theorem Iso.refl (P : Ends k A) : Iso P P :=
  ⟨⟨LinearEquiv.refl _ _⟩,⟨LinearEquiv.refl _ _⟩⟩

theorem Iso.symm (h : Iso P Q) : Iso Q P :=
  ⟨h.1.map LinearEquiv.symm,h.2.map LinearEquiv.symm⟩

theorem Iso.trans (h : Iso P Q) (g : Iso Q R) : Iso P R :=
  let ⟨⟨x⟩,⟨y⟩⟩ := h
  ⟨g.1.map x.trans,g.2.map y.trans⟩

theorem Iso.sum (h : Iso P Q) (g : Iso R T) : Iso (P.sum R) (Q.sum T) :=
  let ⟨⟨x⟩,⟨y⟩⟩ := h
  ⟨g.1.map x.prodCongr,g.2.map y.prodCongr⟩

end Ends
end LiftingProblem.BT3.FinitePart
