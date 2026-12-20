module
public import LiftingProblem.BT3GridStep

/-! # B2. Simultaneous subspace tests with unequal lengths -/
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
open Grid
namespace Mixed
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ι → Obj k A}
  {H : ∀ i, Family W (M i)} {mems : ∀ i, M i ∈ C}
  {ra : ResidueAction C W B U} {m : Indecomposable A U.V}
  {n : ι → ℕ} [IsSepClosed k] (w : ∀ i, Chart ra m (mems i) (H i) (n i))

variable {v : ℕ}

abbrev Vectors (D : Type u) {ι : Type} (n : ι → ℕ) (v : ℕ) := Rows n → Fin v → D

def insert (x : Vectors (Residue U) n v) : Fiber B (total H (fun _ ↦ v)) U :=
  join B (rowFam H (fun _ ↦ v)) U fun j ↦
    (w j.1).shift.coords.symm (fun i ↦ x ⟨j.1,i⟩ j.2)

def read : Fiber B (total H (fun _ ↦ v)) U →ₗ[k] Vectors (Residue U) n v :=
  LinearMap.pi fun i ↦ LinearMap.pi fun a ↦
    (LinearMap.proj i.2).comp ((w i.1).shift.coords.toLinearMap.comp
      (fiberMap (seen_out B (rowFam H (fun _ ↦ v)) ⟨i.1,a⟩) U))

theorem read_insert (x : Vectors (Residue U) n v) : read w (insert w x) = x := by
  funext i a
  change (w i.1).shift.coords (fiberMap (seen_out B (rowFam H (fun _ ↦ v)) ⟨i.1,a⟩) U
    (insert w x)) i.2 = _
  rw [insert,project_join,LinearEquiv.apply_symm_apply]

omit [DecidableEq ι] in
theorem read_op (p : Module.End A U.V) (x : Fiber B (total H (fun _ ↦ v)) U) :
    read w (rightOp B (total H (fun _ ↦ v)) U p x) = headMap k _ p • read w x := by
  funext i a
  change (w i.1).shift.coords (fiberMap (seen_out B (rowFam H (fun _ ↦ v)) ⟨i.1,a⟩) U
    (rightOp B (total H (fun _ ↦ v)) U p x)) i.2 = _
  rw [fiber_commute]
  exact (w i.1).shift.coords_smul (headMap k _ p) _ i.2

def piece (L : Submodule (Residue U) (Vectors (Residue U) n v)) :
    Piece B (total H (fun _ ↦ v)) U where
  carrier := (L.restrictScalars k).comap (read w)
  stable p x h := by
    change read w (rightOp _ _ _ _ _) ∈ L
    rw [read_op]
    exact L.smul_mem _ h

def block (r : corner B (total H (fun _ ↦ v))) (i j : Rows n) : Square (Residue U) v :=
  Matrix.of fun a b ↦ (w j.1).mat (w i.1)
    (entry B (rowFam H (fun _ ↦ v)) r ⟨i.1,a⟩ ⟨j.1,b⟩) i.2 j.2

def applyBlocks {D : Type u} [Ring D] (r : Rows n → Rows n → Square D v)
    (x : Vectors D n v) : Vectors D n v :=
  fun i a ↦ ∑ j, ∑ b, r i j a b * x j b

theorem read_action (r : corner B (total H (fun _ ↦ v))) (x : Vectors (Residue U) n v) :
    read w (cornerAction B (total H (fun _ ↦ v)) U r (insert w x)) =
      applyBlocks (block w r) x := by
  funext i a
  change (w i.1).shift.coords (fiberMap (seen_out B (rowFam H (fun _ ↦ v)) ⟨i.1,a⟩) U
    (cornerAction B (total H (fun _ ↦ v)) U r (insert w x))) i.2 = ∑ j, ∑ b, _
  rw [insert,project_left,map_sum,Fintype.sum_sigma,Fintype.sum_sigma]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h := (w j).apply_mat (w i.1) (entry B (rowFam H (fun _ ↦ v)) r ⟨i.1,a⟩ ⟨j,b⟩)
    ((w j).shift.coords.symm (fun z ↦ x ⟨j,z⟩ b)) i.2
  rw [LinearEquiv.apply_symm_apply] at h
  exact h

variable [Module.Finite k A]

theorem on_diag (e : Distinct B H) (r : (corner B (total H (fun _ ↦ v)))ˣ) (i : ι) :
    ∃ g : (Square (Residue U) v)ˣ, ∀ a, block w r.val ⟨i,a⟩ ⟨i,a⟩ = g.val := by
  let f : corner B (total H (fun _ ↦ v)) →ₐ[k] Square (Residue U) v :=
    (w i).e.toAlgHom.mapMatrix.comp
      ((Pi.evalAlgHom k (fun j ↦ Square (Head (corner B (H j))) v) i).comp
        (headBlocks e (fun _ ↦ v)))
  refine ⟨Units.map f.toMonoidHom r,fun a ↦ Matrix.ext fun b c ↦ ?_⟩
  exact ((w i).diagonal (diag B H (fun _ ↦ v) r.val i b c) a a le_rfl).trans (ite_eq_left rfl)

theorem off_diag [Infinite k] (e₀ : Distinct B H) (tor : Torsion C) (nf : FiberNF C W B U)
    (r : corner B (total H (fun _ ↦ v))) (i j : Rows n)
    (u : i ≠ j) (h : ¬ precedes w j i) : block w r i j = 0 := by
  obtain ⟨i,a⟩ := i
  obtain ⟨j,b⟩ := j
  apply Matrix.ext
  intro c d
  by_cases e : j = i
  · subst j
    have p : a ≠ b := fun e ↦ u (e ▸ rfl)
    by_cases z : a < b
    · exact ((w i).diagonal (diag B H (fun _ ↦ v) r i c d) a b z.le).trans (ite_eq_right p)
    exact (h ((same_chain w e₀ tor nf i b a).mpr (by omega))).elim
  by_contra n
  exact h ⟨_,⟨(w j).mem (w i) (entry B (rowFam H (fun _ ↦ v)) r ⟨i,c⟩ ⟨j,d⟩),
    fun t ↦ (e t).elim⟩,n⟩

end Mixed
end Direct
end Extension
end LiftingProblem.BT3.FinitePart
