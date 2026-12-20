module
public import LiftingProblem.BT3Several

/-! # B. Projecting independent sections of different indecomposables -/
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
structure Section (B : Set (Obj k A)) (F : Family W X) (U : Obj k A)
    (V : Type u) [AddCommGroup V] [Module k V] where
  l : Head (corner B F) →ₐ[k] Module.End k V
  d : Residue U →ₐ[k] Module.End k V
  commute : ∀ r s, Commute (l r) (d s)
  inc : V →ₗ[k] Fiber B F U
  proj : Fiber B F U →ₗ[k] V
  left : ∀ r x, proj (cornerAction B F U r (inc x)) = l (headMap k _ r) x
  right : ∀ p x, proj (rightOp B F U p (inc x)) = d (headMap k _ p) x

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ι → Obj k A}
    {H : ∀ i, Family W (M i)} {E : ι → Type u}
    [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)] (n : ι → ℕ)

variable (w : ∀ i, Section B (H i) U (E i))

def Separate : Prop := ∀ i j, i ≠ j → ∀ r : morphisms B (H j) (H i),
  ∀ x, (w i).proj (onFiber B (H j) (H i) U r ((w j).inc x)) = 0

def place (x : RowSpace E n) : Fiber B (total H n) U :=
  join B (rowFam H n) U fun a ↦ (w a.1).inc (x a.1 a.2)

def read (i : ι) (a : Fin (n i)) : Fiber B (total H n) U →ₗ[k] E i :=
  (w i).proj.comp (fiberMap (seen_out B (rowFam H n) ⟨i,a⟩) U)

theorem read_right [IsSepClosed k] (ra : ResidueAction C W B U)
    (a : Obj.direct (fun j : Rows n ↦ M j.1) ∈ C) (m : Indecomposable A U.V)
    (s : Residue U) (x : RowSpace E n) (i : ι) (b : Fin (n i)) :
    read n w i b (action ra a m (total H n) s (place n w x)) = (w i).d s (x i b) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective s
  change (w i).proj (fiberMap (seen_out B (rowFam H n) ⟨i,b⟩) U
    (rightOp B (total H n) U p (place n w x))) = _
  rw [fiber_commute,place,project_join]
  exact (w i).right p (x i b)

theorem read_left (h : Separate w) (e : Distinct B H)
    (r : corner B (total H n)) (x : RowSpace E n) (i : ι) (b : Fin (n i)) :
    read n w i b (cornerAction B (total H n) U r (place n w x)) =
      ∑ j, (w i).l (headBlocks e n r i b j) (x i j) := by
  unfold read place
  rw [LinearMap.comp_apply,project_left,map_sum,Fintype.sum_sigma,Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun j _ ↦ (w i).left (diag B H n r i b j) (x i j)
  · exact fun j _ ne ↦ Finset.sum_eq_zero fun y _ ↦ h i j (Ne.symm ne) _ (x j y)
  · simp


theorem separate_orbits [IsSepClosed k] (t : Torsion C) (ra : ResidueAction C W B U)
    (m : Indecomposable A U.V) (nf : FiberNF C W B U) (members : ∀ i, M i ∈ C)
    (h : Separate w) (e : Distinct B H) (c : ℕ) :
    Several (fun i ↦ (w i).l) (fun i ↦ (w i).d) n c := by
  intro x
  have a := t.direct (fun j : Rows n ↦ M j.1) (fun j ↦ members j.1)
  let y := fun p b ↦ place n w (x p b)
  obtain ⟨f,g⟩ := fiber_repeat a nf (fun p ↦ generatedPiece ra a m (y p))
  refine ⟨f,fun p q ↦ ?_⟩
  obtain ⟨u,⟨r,v⟩,s,_⟩ := g q p
  let z := cornerUnit u r s
  let d := action ra a m (total H n)
  have gen (b : Fin c) : ∃ l : Fin c → Residue U,
      ∑ j, d (l j) (y (f p) j) = cornerAction B (total H n) U z.val (y (f q) b) :=
    v _ (generator_mem d (y (f q)) b)
  choose l hl using gen
  refine ⟨Units.map (headBlocks e n).toMonoidHom z,Matrix.of l,fun i b j ↦ ?_⟩
  refine (read_left n w h e z.val (x (f q) b) i j).symm.trans ?_
  have eq := congrArg (read n w i j) (hl b).symm
  rw [map_sum] at eq
  exact eq.trans (Finset.sum_congr rfl fun o _ ↦ read_right n w ra a m (l b o) (x (f p) o) i j)

theorem separate_test [IsSepClosed k] [Infinite k] [∀ i, Module.Finite k (E i)]
    [Nonempty ι] (t : Torsion C) (ra : ResidueAction C W B U)
    (m : Indecomposable A U.V) (nf : FiberNF C W B U) (members : ∀ i, M i ∈ C)
    (h : Separate w) (e : Distinct B H) (pos : ∀ i, n i ≠ 0) (c : ℕ) :
    c * (∑ i, n i * finrank k (E i)) <
      (∑ i, n i * n i * finrank k (Head (corner B (H i)))) + c*c*finrank k (Residue U) := by
  have : ∀ i, NeZero (n i) := fun i ↦ ⟨pos i⟩
  have : ∀ i, Nontrivial (Head (corner B (H i))) :=
    fun i ↦ (corner_field (e.atom i)).nontrivial
  have : Nontrivial (Heads B H n) := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have : Nontrivial (Square (Head (corner B (H i))) (n i)) := inferInstance
    exact ⟨0,1,fun eq ↦ zero_ne_one (α := Square (Head (corner B (H i))) (n i)) (congrFun eq i)⟩
  exact several_bound _ _ _ (fun i ↦ (w i).commute)
    (separate_orbits n w t ra m nf members h e c)

end Direct
end Extension
end LiftingProblem.BT3.FinitePart
