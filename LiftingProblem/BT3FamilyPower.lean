module
public import LiftingProblem.BT3FiberOrbits

/-! # B. Direct sums of a fixed family -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C W : Set (Obj k A)} {X Y Z T U V : Obj k A}
theorem Torsion.iso (t : Torsion C) (a : X ∈ C) (e : X.V ≃ₗ[A] Y.V) : Y ∈ C :=
  t.quotient (X := X) e.toLinearMap e.surjective a

theorem Torsion.sum {W : Set (Obj k A)} {X Y : Obj k A} (w : Torsion W)
    (a : X ∈ W) (b : Y ∈ W) : X.sum Y ∈ W := by
  let f := LinearMap.fst A X.V Y.V
  let j := LinearMap.inr A X.V Y.V
  have i := LinearEquiv.ofInjective j (show Injective j from fun x y e ↦ congrArg Prod.snd e)
  have m : (X.sum Y).sub (ker f) ∈ W :=
    w.iso b (i.trans (LinearEquiv.ofEq _ _ (LinearMap.range_inr A X.V Y.V)))
  exact w.ext (X.sum Y) (ker f) m
    (w.iso a (f.quotKerEquivOfSurjective (fun x ↦ ⟨(x,0),rfl⟩)).symm)

theorem Torsion.power {W : Set (Obj k A)} {P : Obj k A} (w : Torsion W)
    (a : P ∈ W) (n : ℕ) : P.power n ∈ W := by
  induction n with
  | zero => exact w.zero _ (inferInstanceAs (Subsingleton (Fin 0 → P.V)))
  | succ n ih => exact w.iso (w.sum a ih) (Fin.consLinearEquiv A (fun _ : Fin (n+1) ↦ P.V))

namespace Extension
variable {B : Set (Obj k A)} {F : Family W X} {G : Family W Y} {u : X.V →ₗ[A] Y.V}
open LiftingProblem.BT3.FinitePart.Subspace

variable {n : ℕ}

def out (X : Obj k A) (i : Fin n) : (X.power n).V →ₗ[A] X.V :=
  LinearMap.proj (φ := fun _ ↦ X.V) i

def into (X : Obj k A) (i : Fin n) : X.V →ₗ[A] (X.power n).V :=
  LinearMap.single A (fun _ ↦ X.V) i

def Family.power (F : Family W X) (n : ℕ) : Family W (X.power n) where
  spaces T := ⨅ i : Fin n, (F.spaces T).comap (pushMap (X := X.power n) (Y := X) T (out X i))
  lower T h _ v := (Submodule.mem_iInf _).mpr fun i ↦ F.lower _ h
    (preserves_of_map (W := Set.univ) (i := LinearMap.id) (j := LinearMap.id) (u := out X i)
      (X := X.power n) (Z := X.power n) (Y := X) (V := X) (out X i) rfl T trivial _ v)
  pull a b p _ v := (Submodule.mem_iInf _).mpr fun i ↦ F.pull a b p _ ((Submodule.mem_iInf _).mp v i)

theorem seen_out (B : Set (Obj k A)) (F : Family W X) (i : Fin n) :
    Seen B (F.power n) F (out X i) := fun _ _ _ a ↦ (Submodule.mem_iInf _).mp a i

theorem seen_into (B : Set (Obj k A)) (F : Family W X) (i : Fin n) :
    Seen B F (F.power n) (into X i) := by
  intro T _ c h
  refine (Submodule.mem_iInf _).mpr fun j ↦ ?_
  change Obj.push T (X.power n) X (out X j) (Obj.push T X (X.power n) (into X i) c) ∈ F.spaces T
  by_cases e : j = i
  · subst j
    rw [show Obj.push T (X.power n) X (out X i) (Obj.push T X (X.power n) (into X i) c) = c
      from Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ Pi.single_eq_same _ _)]
    exact h
  · rw [show Obj.push T (X.power n) X (out X j) (Obj.push T X (X.power n) (into X i) c) = 0
      from Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ Pi.single_eq_of_ne e _)]
    exact (F.spaces T).zero_mem


def fullBlocks (B : Set (Obj k A)) (F : Family W X) (n : ℕ) :
    corner B (F.power n) →ₐ[k] Square (Module.End A X.V) n :=
  (endVecAlgEquivMatrixEnd (Fin n) k A X.V).toAlgHom.comp (corner B (F.power n)).val

def blocks (B : Set (Obj k A)) (F : Family W X) (n : ℕ) :
    corner B (F.power n) →ₐ[k] Square (corner B F) n :=
  let g := (corner B F).val.mapMatrix (m := Fin n)
  let f := fullBlocks B F n
  let v := fun r : corner B (F.power n) ↦ Matrix.of fun i j : Fin n ↦
    (⟨f r i j,show Seen B F F (f r i j) from fun T m c h ↦
      seen_out B F i T m _ ((show Seen B (F.power n) (F.power n) r.val from r.property)
        T m _ (seen_into B F j T m c h))⟩ : corner B F)
  have inj : Injective g := Matrix.map_injective Subtype.val_injective
  { toFun := v
    map_zero' := inj ((map_zero f).trans (map_zero g).symm)
    map_one' := inj ((map_one f).trans (map_one g).symm)
    map_add' := fun r s ↦ inj ((map_add f r s).trans (map_add g (v r) (v s)).symm)
    map_mul' := fun r s ↦ inj ((map_mul f r s).trans (map_mul g (v r) (v s)).symm)
    commutes' := fun t ↦ inj ((f.commutes t).trans (g.commutes t).symm) }

theorem blocks_injective (B : Set (Obj k A)) (F : Family W X) (n : ℕ) :
    Injective (blocks B F n) :=
  fun _ _ e ↦ Subtype.ext ((endVecAlgEquivMatrixEnd (Fin n) k A X.V).injective
    (congrArg (corner B F).val.mapMatrix e))

theorem corner_power_le (B : Set (Obj k A)) (F : Family W X) (n : ℕ) :
    finrank k (corner B (F.power n)) ≤ n*n*finrank k (corner B F) := by
  simpa only [Square,finrank_matrix,Fintype.card_fin] using
    finrank_le_finrank_of_injective (f := (blocks B F n).toLinearMap) (blocks_injective B F n)

end Extension
end LiftingProblem.BT3.FinitePart
