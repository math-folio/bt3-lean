module
public import LiftingProblem.BT3ColumnAction

/-! # B. From fixed-object finiteness to a dimension test -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C W : Set (Obj k A)} {X Y Z T U V : Obj k A}
namespace Extension
variable {B : Set (Obj k A)} {F : Family W X} {G : Family W Y} {u : X.V →ₗ[A] Y.V}
open LiftingProblem.BT3.FinitePart.Subspace

def cornerAction (B : Set (Obj k A)) (F : Family W X) (U : Obj k A) :
    corner B F →ₐ[k] Module.End k (Fiber B F U) where
  toFun r := fiberMap (show Seen B F F r.val from r.property) U
  map_zero' := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨c,rfl⟩ := (floorSpace B F U).mkQ_surjective x
    exact map_zero (floorSpace B F U).mkQ
  map_one' := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨c,rfl⟩ := (floorSpace B F U).mkQ_surjective x
    rfl
  map_mul' r s := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨c,rfl⟩ := (floorSpace B F U).mkQ_surjective x
    rfl
  map_add' r s := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨c,rfl⟩ := (floorSpace B F U).mkQ_surjective x
    rfl
  commutes' t := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨c,rfl⟩ := (floorSpace B F U).mkQ_surjective x
    rfl

def cornerUnit (e : X.V ≃ₗ[A] X.V) (a : Seen B F F e.toLinearMap)
    (b : Seen B F F e.symm.toLinearMap) : (corner B F)ˣ where
  val := ⟨_,a⟩
  inv := ⟨_,b⟩
  val_inv := Subtype.ext (LinearMap.ext fun x ↦ e.apply_symm_apply x)
  inv_val := Subtype.ext (LinearMap.ext fun x ↦ e.symm_apply_apply x)

theorem fiber_repeat (a : X ∈ C) (nf : FiberNF C W B U) (L : ℕ → Piece B F U) :
    ∃ e : ℕ ↪ ℕ, ∀ i j, FiberIso (L (e i)) (L (e j)) := by
  let s : Setoid ℕ := {
    r := fun i j ↦ FiberIso (L i) (L j)
    iseqv := {
      refl := fun i ↦ by
        have h : Seen B F F (LinearEquiv.refl A X.V).toLinearMap := fun _ _ _ m ↦ m
        have l : FiberArrow (L i) (L i) (LinearEquiv.refl A X.V).toLinearMap := by
          refine ⟨h,fun x v ↦ ?_⟩
          obtain ⟨c,rfl⟩ := (floorSpace B F U).mkQ_surjective x
          exact v
        exact ⟨LinearEquiv.refl _ _,l,l⟩
      symm := by rintro _ _ ⟨e,h,g⟩; exact ⟨e.symm,g,h⟩
      trans := by
        rintro i j l ⟨e,⟨a,b⟩,c,d⟩ ⟨f,⟨p,q⟩,r,t⟩
        refine ⟨e.trans f,⟨fun T m x y ↦ p T m _ (a T m x y),?_⟩,
          fun T m x y ↦ c T m _ (r T m x y),?_⟩
        · intro x v
          obtain ⟨z,rfl⟩ := (floorSpace B F U).mkQ_surjective x
          exact q _ (b _ v)
        · intro x v
          obtain ⟨z,rfl⟩ := (floorSpace B F U).mkQ_surjective x
          exact d _ (t _ v) } }
  exact homogeneous_of_repeat s (fun f ↦ nf X a F (L ∘ f))

variable [IsSepClosed k] (ra : ResidueAction C W B U) (a : X ∈ C) (m : Indecomposable A U.V)

def generatedPiece {c : ℕ} (x : Fin c → Fiber B F U) : Piece B F U where
  carrier := generated (action ra a m F) x
  stable p := generated_stable (action ra a m F) x (Ideal.Quotient.mk _ p)


include ra a m in
theorem fiber_columns [Module.Finite k A] [Infinite k] [Nontrivial X.V] (nf : FiberNF C W B U)
    (F : Family W X) (c : ℕ) :
    c * finrank k (Fiber B F U) < finrank k (corner B F) + c*c*finrank k (Residue U) := by
  have h (r : corner B F) (s : Residue U) :
      Commute (cornerAction B F U r) (action ra a m F s) := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective s
    exact LinearMap.ext (fiber_commute (show Seen B F F r.val from r.property) p)
  apply column_dimension (cornerAction B F U) (action ra a m F) h
  intro x
  obtain ⟨e,t⟩ := fiber_repeat a nf (fun i ↦ generatedPiece ra a m (x i))
  refine ⟨e,fun i j ↦ ?_⟩
  obtain ⟨g,⟨p,q⟩,r,_⟩ := t j i
  exact ⟨cornerUnit g p r,fun b ↦ q _ (generator_mem (action ra a m F) (x (e j)) b)⟩

end Extension
end LiftingProblem.BT3.FinitePart
