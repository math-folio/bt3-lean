module
public import LiftingProblem.BT3DirectFamily

/-! # B. Head matrices on the isotypic summands -/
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
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ι → Obj k A}
    (B : Set (Obj k A)) (H : ∀ i, Family W (M i))
    (n : ι → ℕ)

abbrev Rows (n : ι → ℕ) := Σ i, Fin (n i)
abbrev rowFam (i : Rows n) := H i.1
abbrev total := family (rowFam H n)
abbrev Heads := ∀ i, Square (Head (corner B (H i))) (n i)

def diag (r : corner B (total H n)) (i : ι) (a b : Fin (n i)) : corner B (H i) :=
  ⟨_,(entry B (rowFam H n) r ⟨i,a⟩ ⟨i,b⟩).property⟩

def via (r s : corner B (total H n)) (i : ι) (a b : Fin (n i)) (j : Rows n) : corner B (H i) :=
  let p := entry B (rowFam H n) r ⟨i,a⟩ j
  let q := entry B (rowFam H n) s j ⟨i,b⟩
  ⟨_,(show Seen B (H j.1) (H i) p.val from p.property).comp
    (show Seen B (H i) (H j.1) q.val from q.property)⟩

theorem diag_mul (r s : corner B (total H n)) (i : ι) (a b : Fin (n i)) :
    diag B H n (r*s) i a b = ∑ j, via B H n r s i a b j :=
  Subtype.ext ((entry_mul B (rowFam H n) r s ⟨i,a⟩ ⟨i,b⟩).trans
    (map_sum (corner B (H i)).val (via B H n r s i a b) Finset.univ).symm)

variable {B H n}
structure Distinct (B : Set (Obj k A)) {M : ι → Obj k A}
    (H : ∀ i, Family W (M i)) : Prop where
  atom : ∀ i, AtomicOn B (H i)
  diff : ∀ i j, i ≠ j → ¬ IsoOn B (H i) (H j)

variable (e : Distinct B H) (n)
include e in
theorem via_zero (r s : corner B (total H n)) (i : ι) (a b : Fin (n i)) (j : ι)
    (h : j ≠ i) (v : Fin (n j)) :
    headMap k _ (via B H n r s i a b ⟨j,v⟩) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr
    (cross_radical (e.atom i) (e.atom j) (e.diff i j (Ne.symm h))
      (show Seen B (H i) (H j) _ from (entry B (rowFam H n) s ⟨j,v⟩ ⟨i,b⟩).property)
      (show Seen B (H j) (H i) _ from (entry B (rowFam H n) r ⟨i,a⟩ ⟨j,v⟩).property))


variable (B H) in
theorem diag_one (i : ι) (a b : Fin (n i)) :
    diag B H n 1 i a b = if a = b then 1 else 0 := by
  split_ifs with h
  · subst b
    exact Subtype.ext (LinearMap.ext fun _ ↦ Pi.single_eq_same _ _)
  · have ne : (⟨i,a⟩ : Rows n) ≠ ⟨i,b⟩ := fun z ↦ h (by simpa using z)
    exact Subtype.ext (LinearMap.ext fun _ ↦ Pi.single_eq_of_ne ne _)

def headLinear (B : Set (Obj k A)) {M : ι → Obj k A} (H : ∀ i, Family W (M i)) (n : ι → ℕ) :
    corner B (total H n) →ₗ[k] Heads B H n where
  toFun r i := Matrix.of fun a b ↦ headMap k _ (diag B H n r i a b)
  map_add' r s := funext fun i ↦ Matrix.ext fun a b ↦
    map_add (headMap k _) (diag B H n r i a b) (diag B H n s i a b)
  map_smul' t r := funext fun i ↦ Matrix.ext fun a b ↦
    map_smul (headMap k _) t (diag B H n r i a b)

def headBlocks (e : Distinct B H) (n : ι → ℕ) : corner B (total H n) →ₐ[k] Heads B H n :=
  AlgHom.ofLinearMap (headLinear B H n)
    (funext fun i ↦ Matrix.ext fun a b ↦ by
      change headMap k _ (diag B H n 1 i a b) = (1 : Square (Head (corner B (H i))) (n i)) a b
      rw [diag_one,Matrix.one_apply]
      split <;> simp)
    (fun r s ↦ funext fun i ↦ Matrix.ext fun a b ↦ by
      change headMap k _ (diag B H n (r*s) i a b) =
        (headLinear B H n r i * headLinear B H n s i) a b
      rw [diag_mul,map_sum,Fintype.sum_sigma,Finset.sum_eq_single i,Matrix.mul_apply]
      · exact Finset.sum_congr rfl fun j _ ↦ map_mul (headMap k _)
          (diag B H n r i a j) (diag B H n s i j b)
      · exact fun j _ m ↦ Finset.sum_eq_zero fun v _ ↦ via_zero n e r s i a b j m v
      · simp)

end Direct
end Extension
end LiftingProblem.BT3.FinitePart
