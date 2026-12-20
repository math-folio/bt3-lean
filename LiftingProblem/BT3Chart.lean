module
public import LiftingProblem.BT3WidthStep

/-! # B1. Coordinates for maps between matching types -/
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

namespace Direct
variable [IsSepClosed k] {ra : ResidueAction C W B U} {m : Indecomposable A U.V}
    {a : X ∈ C} {b : Y ∈ C} {c : Z ∈ C} {n p q : ℕ}

structure Chart (ra : ResidueAction C W B U) (m : Indecomposable A U.V) (a : X ∈ C)
    (F : Family W X) (n : ℕ) where
  e : Head (corner B F) ≃ₐ[k] Residue U
  shift : Shift (cornerAction B F U) (action ra a m F) e n

namespace Chart
variable (s : Chart ra m a F n) (t : Chart ra m b G p)

def mat (r : morphisms B F G) : Matrix (Fin p) (Fin n) (Residue U) :=
  Matrix.of fun i j ↦ t.shift.coords (onFiber B F G U r (s.shift.v j)) i

theorem commutes (r : morphisms B F G) (y : Residue U) (x : Fiber B F U) :
    onFiber B F G U r (action ra a m F y x) = action ra b m G y (onFiber B F G U r x) := by
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact fiber_commute (show Seen B F G r.val from r.property) u x

theorem apply_mat (r : morphisms B F G) (x : Fiber B F U) (i : Fin p) :
    t.shift.coords (onFiber B F G U r x) i =
      ∑ j, s.mat t r i j * s.shift.coords x j := by
  have e := congrArg (fun y ↦ t.shift.coords (onFiber B F G U r y) i) (s.shift.expand x).symm
  refine e.trans ?_
  simp only [map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [commutes (b := b),t.shift.coords_smul,(test_field m).mul_comm]
  rfl

def selfMat : corner B F →ₐ[k] Square (Residue U) n :=
  s.shift.matrix (test_field m) (actions_commute ra a m F)

theorem diagonal [Module.Finite k A] (r : corner B F) (i j : Fin n) (h : i ≤ j) :
    s.selfMat r i j = if i = j then s.e (headMap k _ r) else 0 :=
  s.shift.triangular (test_field m) (actions_commute ra a m F) r i j h

def space : Submodule k (Matrix (Fin p) (Fin n) (Residue U)) :=
  LinearMap.range (show morphisms B F G →ₗ[k] Matrix (Fin p) (Fin n) (Residue U) from
    { toFun := s.mat t
      map_add' := fun r v ↦ Matrix.ext fun i j ↦ by
        simp only [mat,Matrix.of_apply,Matrix.add_apply,map_add,LinearMap.add_apply,Pi.add_apply]
      map_smul' := fun y r ↦ Matrix.ext fun i j ↦ by
        simp only [mat,Matrix.of_apply,Matrix.smul_apply,map_smul,LinearMap.smul_apply,Pi.smul_apply,
          RingHom.id_apply] })

theorem mem (r : morphisms B F G) : s.mat t r ∈ s.space t := mem_range_self _ r

theorem compose {H : Family W Z} (u : Chart ra m c H q)
    {x : Matrix (Fin p) (Fin n) (Residue U)} {y : Matrix (Fin q) (Fin p) (Residue U)}
    (hx : x ∈ s.space t) (hy : y ∈ t.space u) : y*x ∈ s.space u := by
  obtain ⟨r,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  have i : Seen B F G r.val := r.property
  have j : Seen B G H v.val := v.property
  refine ⟨⟨_,j.comp i⟩,Matrix.ext fun b z ↦ ?_⟩
  change u.shift.coords (fiberMap (j.comp i) U (s.shift.v z)) b =
    (t.mat u v * s.mat t r) b z
  rw [fiber_comp j i,Matrix.mul_apply]
  exact t.apply_mat u v _ b

end Chart
end Direct
end Extension
end LiftingProblem.BT3.FinitePart
