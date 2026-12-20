module
public import LiftingProblem.BT3Mixed

/-! # B2. The projected action on stages of any length -/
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

def Test (D : Type u) [Field D] (r : Rows n → Rows n → Prop) : Prop :=
  ∀ (v : ℕ) (Q : ℕ → Submodule D (Vectors D n v)), ∃ p q, p ≠ q ∧
    ∃ (g : ι → (Square D v)ˣ) (R : Rows n → Rows n → Square D v),
      (∀ i, R i i = (g i.1).val) ∧ (∀ i j, i ≠ j → ¬ r j i → R i j = 0) ∧
      ∀ x ∈ Q p, applyBlocks R x ∈ Q q

theorem test [Module.Finite k A] [Infinite k] (e : Distinct B H) (tor : Torsion C)
    (nf : FiberNF C W B U) :
    let _ := (test_field m).toField
    Test (Residue U) (precedes w) := by
  let _ := (test_field m).toField
  intro _ v Q
  have a := tor.direct (fun j : Rows (fun _ : ι ↦ v) ↦ M j.1) (fun j ↦ mems j.1)
  obtain ⟨p,q,h,u,⟨r,f⟩,s,_⟩ := nf _ a (total H (fun _ ↦ v)) (fun p ↦ piece w (Q p))
  let z := cornerUnit u r s
  choose g t using on_diag w e z
  refine ⟨p,q,h,g,block w z.val,fun i ↦ t i.1 i.2,off_diag w e tor nf z.val,fun x b ↦ ?_⟩
  rw [← read_action]
  have c : insert w x ∈ (piece w (Q p)).carrier := by
    change read w (insert w x) ∈ Q p
    rwa [read_insert]
  exact f _ c

end Mixed
end Direct
end Extension
end LiftingProblem.BT3.FinitePart
