module
public import LiftingProblem.BT3Chart

/-! # B1. Simultaneous equations on all the coordinates of matching types -/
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
abbrev Config (D : Type u) (ι : Type) (n v c : ℕ) :=
  Fin c → ι → Fin v → Fin n → D
abbrev Blocks (D : Type u) (ι : Type) (n v : ℕ) :=
  ι → ι → Fin v → Fin v → Square D n

def Diagram {D : Type u} [Ring D] {ι : Type} [Fintype ι] {n : ℕ} [Algebra k D]
    (S : ι → ι → Submodule k (Square D n)) : Prop :=
  ∀ (v c : ℕ) (x : ℕ → Config D ι n v c), ∃ p q, p ≠ q ∧
    ∃ (r : Blocks D ι n v) (s : Square D c),
      (∀ i j a b, r i j a b ∈ S i j) ∧
      (∀ i, ∃ h : (Square D v)ˣ, ∀ a b z u, z ≤ u →
        r i i a b z u = if z = u then h.val a b else 0) ∧
      ∀ i a z y, (∑ j, ∑ b, ∑ u, r i j a b z u * x p y j b u) =
        ∑ o, s y o * x q o i a z
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ι → Obj k A}
  {H : ∀ i, Family W (M i)} {mems : ∀ i, M i ∈ C}
  {ra : ResidueAction C W B U} {m : Indecomposable A U.V}
  {n : ℕ} [IsSepClosed k] (w : ∀ i, Chart ra m (mems i) (H i) n)

variable {v : ℕ}

def chartBlocks (r : corner B (total H (fun _ ↦ v))) : Blocks (Residue U) ι n v :=
  fun i j a b ↦ (w j).mat (w i) (entry B (rowFam H (fun _ ↦ v)) r ⟨i,a⟩ ⟨j,b⟩)

def insertVec (x : ι → Fin v → Fin n → Residue U) :
    Fiber B (total H (fun _ ↦ v)) U :=
  join B (rowFam H (fun _ ↦ v)) U fun j ↦ (w j.1).shift.coords.symm (x j.1 j.2)

def readVec (i : ι) (a : Fin v) (z : Fin n) :
    Fiber B (total H (fun _ ↦ v)) U →ₗ[k] Residue U :=
  (LinearMap.proj z).comp ((w i).shift.coords.toLinearMap.comp
    (fiberMap (seen_out B (rowFam H (fun _ ↦ v)) ⟨i,a⟩) U))

theorem insert_left (r : corner B (total H (fun _ ↦ v)))
    (x : ι → Fin v → Fin n → Residue U) (i : ι) (a : Fin v) (z : Fin n) :
    readVec w i a z (cornerAction B (total H (fun _ ↦ v)) U r (insertVec w x)) =
      ∑ j, ∑ b, ∑ u, chartBlocks w r i j a b z u * x j b u := by
  unfold readVec insertVec
  rw [LinearMap.comp_apply,LinearMap.comp_apply,project_left,map_sum,map_sum,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have h := (w j).apply_mat (w i) (entry B (rowFam H (fun _ ↦ v)) r ⟨i,a⟩ ⟨j,b⟩)
    ((w j).shift.coords.symm (x j b)) z
  rw [LinearEquiv.apply_symm_apply] at h
  exact h

theorem insert_right (a : Obj.direct (fun j : Rows (fun _ : ι ↦ v) ↦ M j.1) ∈ C)
    (s : Residue U) (x : ι → Fin v → Fin n → Residue U) (i : ι) (b : Fin v) (z : Fin n) :
    readVec w i b z (action ra a m (total H (fun _ ↦ v)) s (insertVec w x)) =
      s * x i b z := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective s
  change (w i).shift.coords (fiberMap (seen_out B (rowFam H (fun _ ↦ v)) ⟨i,b⟩) U
    (rightOp B (total H (fun _ ↦ v)) U p (insertVec w x))) z = _
  rw [fiber_commute,insertVec,project_join]
  have e := (w i).shift.coords_smul (headMap k _ p) ((w i).shift.coords.symm (x i b)) z
  rw [LinearEquiv.apply_symm_apply] at e
  exact e


theorem diag_blocks [Module.Finite k A] (e : Distinct B H)
    (r : (corner B (total H (fun _ ↦ v)))ˣ) (i : ι) :
    ∃ h : (Square (Residue U) v)ˣ, ∀ a b z u, z ≤ u →
      chartBlocks w r.val i i a b z u = if z = u then h.val a b else 0 := by
  let f : corner B (total H (fun _ ↦ v)) →ₐ[k] Square (Residue U) v :=
    (w i).e.toAlgHom.mapMatrix.comp
      ((Pi.evalAlgHom k (fun j ↦ Square (Head (corner B (H j))) v) i).comp
        (headBlocks e (fun _ ↦ v)))
  exact ⟨Units.map f.toMonoidHom r,fun a b z u h ↦
    (w i).diagonal (diag B H (fun _ ↦ v) r.val i a b) z u h⟩

theorem diagram [Module.Finite k A] (t : Torsion C) (nf : FiberNF C W B U)
    (e : Distinct B H) : Diagram (fun i j ↦ (w j).space (w i)) := by
  intro v c x
  let n := fun _ : ι ↦ v
  have a := t.direct (fun j : Rows n ↦ M j.1) (fun j ↦ mems j.1)
  let y := fun p b ↦ insertVec w (x p b)
  obtain ⟨p,q,h,u,⟨r,f⟩,s,_⟩ := nf _ a (total H n) (fun p ↦ generatedPiece ra a m (y p))
  let z := cornerUnit u r s
  let d := action ra a m (total H n)
  have gen (b : Fin c) : ∃ l : Fin c → Residue U,
      ∑ j, d (l j) (y q j) = cornerAction B (total H n) U z.val (y p b) :=
    f _ (generator_mem d (y p) b)
  choose l hl using gen
  refine ⟨p,q,h,chartBlocks w z.val,Matrix.of l,fun i j a b ↦ (w j).mem (w i)
    (entry B (rowFam H n) z.val ⟨i,a⟩ ⟨j,b⟩),diag_blocks w e z,fun i b j o ↦ ?_⟩
  refine (insert_left w z.val (x p o) i b j).symm.trans ?_
  have eq := congrArg (readVec w i b j) (hl o).symm
  rw [map_sum] at eq
  exact eq.trans (Finset.sum_congr rfl fun u _ ↦ insert_right w a (l o u) (x q u) i b j)

end Direct
end Extension
end LiftingProblem.BT3.FinitePart
