module
public import LiftingProblem.BT3FlagStep

/-! # B. Maps between distinct indecomposable families -/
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

variable {H : Family W Z} {v : Y.V →ₗ[A] Z.V}

theorem Seen.comp (b : Seen B G H v) (a : Seen B F G u) : Seen B F H (v.comp u) :=
  fun T m c h ↦ b T m _ (a T m c h)

theorem fiber_comp (b : Seen B G H v) (a : Seen B F G u) (x : Fiber B F U) :
    fiberMap (b.comp a) U x = fiberMap b U (fiberMap a U x) :=
  let ⟨_,h⟩ := (floorSpace B F U).mkQ_surjective x
  h ▸ rfl

def morphisms (B : Set (Obj k A)) (F : Family W X) (G : Family W Y) :
    Submodule k (X.V →ₗ[A] Y.V) where
  carrier := {f | Seen B F G f}
  zero_mem' := fun T _ _ _ ↦ (G.spaces T).zero_mem
  add_mem' := fun {_ _} a b T m c h ↦ (G.spaces T).add_mem (a T m c h) (b T m c h)
  smul_mem' := fun t {_} a T m c h ↦ (G.spaces T).smul_mem t (a T m c h)

def onFiber (B : Set (Obj k A)) (F : Family W X) (G : Family W Y) (U : Obj k A) :
    morphisms B F G →ₗ[k] (Fiber B F U →ₗ[k] Fiber B G U) where
  toFun f := fiberMap (show Seen B F G f.val from f.property) U
  map_add' _ _ := LinearMap.ext fun x ↦
    let ⟨_,h⟩ := (floorSpace B F U).mkQ_surjective x
    h ▸ rfl
  map_smul' _ _ := LinearMap.ext fun x ↦
    let ⟨_,h⟩ := (floorSpace B F U).mkQ_surjective x
    h ▸ rfl

theorem iso_of_retract (a : AtomicOn B F) (b : AtomicOn B G)
    (p : Seen B F G u) {g : Y.V →ₗ[A] X.V} (q : Seen B G F g)
    (e : g.comp u = LinearMap.id) : IsoOn B F G := by
  have h : (u.comp g).comp (u.comp g) = u.comp g :=
    LinearMap.ext fun x ↦ congrArg u (DFunLike.congr_fun e (g x))
  rcases b.2 _ (p.comp q) h with m | m
  · have := a.1
    obtain ⟨x,n⟩ := exists_ne (0 : X.V)
    have i : Injective u := LeftInverse.injective (fun y ↦ DFunLike.congr_fun e y : LeftInverse g u)
    exact (n (i ((congrArg u (DFunLike.congr_fun e x)).symm.trans
      ((DFunLike.congr_fun m (u x)).trans (map_zero u).symm)))).elim
  · exact ⟨LinearEquiv.ofLinearMap u g m e,p,q⟩

theorem cross_radical (a : AtomicOn B F) (b : AtomicOn B G) (ne : ¬ IsoOn B F G)
    (p : Seen B F G u) {g : Y.V →ₗ[A] X.V} (q : Seen B G F g) :
    (⟨g.comp u,q.comp p⟩ : corner B F) ∈ Ring.jacobson (corner B F) := by
  apply radical_of_nonunit k (corner_connected a)
  rintro ⟨e,h⟩
  let w := (↑e⁻¹ : corner B F)
  have l : Seen B F F w.val := w.property
  apply ne
  apply iso_of_retract a b p (l.comp q)
  have z : w * (⟨g.comp u,q.comp p⟩ : corner B F) = 1 := h ▸ e.inv_val
  exact congrArg Subtype.val z

end Extension
end LiftingProblem.BT3.FinitePart
