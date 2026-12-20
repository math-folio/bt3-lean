module
public import LiftingProblem.BT3Degree

/-! # B. The degree and length bounds for an actual fiber -/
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

variable [IsSepClosed k] (t : Torsion C) (ra : ResidueAction C W B U) (a : X ∈ C)
    (m : Indecomposable A U.V) (nf : FiberNF C W B U)

variable [Infinite k]
include t nf in
theorem test_bound (atF : AtomicOn B F) (b : ℕ)
    (test : LiftingProblem.BT3.FinitePart.Subspace.Test (cornerAction B F U) (action ra a m F)
      (2*finrank k (Residue U)) (b*finrank k (Residue U))) :
    b < 4 * finrank k (Head (corner B F)) * finrank k (Residue U) := by
  obtain ⟨Z,S,_,_,_,_,_,_,g,c,v,h,eq⟩ := test
  have := (test_field m).nontrivial
  have := (corner_field atF).nontrivial
  have p : 0 < finrank k (Residue U) := finrank_pos
  have : NeZero (2 * finrank k (Residue U)) := ⟨by omega⟩
  have o : g.Orbits := by
    intro x
    obtain ⟨e,w⟩ := matrix_orbits t ra a m nf (fun i ↦ v (x i))
    refine ⟨e,fun i j ↦ ?_⟩
    obtain ⟨r,s,rw⟩ := w i j
    obtain ⟨y,u⟩ := eq r.val s _ _ rw
    exact ⟨Units.map (headMap k (corner B F)).mapMatrix.toMonoidHom r,y,u⟩
  have mlt := g.dimension o
  rw [h,add_comm (finrank k S)] at mlt
  simp only [Square,finrank_matrix,Fintype.card_fin] at mlt
  have ht := Nat.lt_of_add_lt_add_right mlt
  rw [show 2*finrank k (Residue U)*(2*finrank k (Residue U))*finrank k (Head (corner B F)) =
    4*finrank k (Head (corner B F))*finrank k (Residue U)*finrank k (Residue U) by ring] at ht
  exact (Nat.mul_lt_mul_right p).mp ht

variable [Module.Finite k A]
include t nf a m ra in
theorem fiber_shape (atF : AtomicOn B F) (nonzero : Nontrivial (Fiber B F U)) :
    Shape (cornerAction B F U) (Residue U) := by
  apply shape_of_tests (d := action ra a m F) (corner_field atF) (test_field m)
    _ (test_bound t ra a m nf atF)
  intro r s
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective s
  exact LinearMap.ext (fiber_commute (show Seen B F F r.val from r.property) p)


end Extension
end LiftingProblem.BT3.FinitePart
