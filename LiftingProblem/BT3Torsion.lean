module
public import LiftingProblem.BT3Brick

/-! # A2. A minimal difference detects inclusion of torsion classes -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

namespace Obj
variable {X Y Z : Obj k A}
def quot (X : Obj k A) (U : Submodule A X.V) : Obj k A where V := X.V ⧸ U

theorem dim_quot (X : Obj k A) (U : Submodule A X.V) :
    (X.quot U).dim + (X.sub U).dim = X.dim :=
  (U.restrictScalars k).finrank_quotient_add_finrank

theorem dim_sub_lt (X : Obj k A) {U : Submodule A X.V} (h : U ≠ ⊤) :
    (X.sub U).dim < X.dim := by
  have n : U.restrictScalars k ≠ ⊤ := mt (Submodule.restrictScalars_eq_top_iff k A _).mp h
  exact Submodule.finrank_lt n

theorem dim_quot_lt (X : Obj k A) {U : Submodule A X.V} (h : U ≠ ⊥) :
    (X.quot U).dim < X.dim := by
  have p : 0 < (X.sub U).dim := finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr h)
  have e := X.dim_quot U
  omega

end Obj

structure Torsion (C : Set (Obj k A)) : Prop where
  zero : ∀ X : Obj k A, Subsingleton X.V → X ∈ C
  quotient : ∀ {X Y : Obj k A} (f : X.V →ₗ[A] Y.V), Surjective f → X ∈ C → Y ∈ C
  ext : ∀ (X : Obj k A) (U : Submodule A X.V), X.sub U ∈ C → X.quot U ∈ C → X ∈ C

variable {C D : Set (Obj k A)} {X Y S : Obj k A}

theorem Torsion.image (t : Torsion C) (h : X ∈ C) (f : X.V →ₗ[A] Y.V) :
    Y.sub (range f) ∈ C :=
  t.quotient (X := X) (Y := Y.sub (range f)) f.rangeRestrict (fun ⟨_,z,hz⟩ ↦ ⟨z,Subtype.ext hz⟩) h

structure LeastDiff (D C : Set (Obj k A)) (S : Obj k A) : Prop where
  mem : S ∈ D
  out : S ∉ C
  small : ∀ X : Obj k A, X ∈ D → X.dim < S.dim → X ∈ C

theorem least_diff (h : ¬ D ⊆ C) : ∃ S, LeastDiff D C S := by
  classical
  obtain ⟨X,hx,n⟩ := Set.not_subset.mp h
  let p := fun d : ℕ ↦ ∃ Z : Obj k A, Z ∈ D ∧ Z ∉ C ∧ Z.dim = d
  have e : ∃ d, p d := ⟨_,X,hx,n,rfl⟩
  obtain ⟨S,hs,ns,eq⟩ := Nat.find_spec e
  exact ⟨S,hs,ns,fun Z hz lt ↦ by
    by_contra bad
    exact (Nat.find_min e (lt.trans_eq eq)) ⟨Z,hz,bad,rfl⟩⟩

theorem LeastDiff.epi (h : LeastDiff D C S) (d : Torsion D) (c : Torsion C)
    (m : X ∈ D) (f : X.V →ₗ[A] S.V) (n : f ≠ 0) : Surjective f := by
  by_contra bad
  have r := h.small _ (d.image m f) (S.dim_sub_lt (mt range_eq_top.mp bad))
  have q := h.small (S.quot (range f))
    (d.quotient (X := S) _ (range f).mkQ_surjective h.mem)
    (S.dim_quot_lt (mt range_eq_bot.mp n))
  exact h.out (c.ext S _ r q)

theorem LeastDiff.brick (h : LeastDiff D C S) (d : Torsion D) (c : Torsion C) :
    Brick A S.V := by
  refine ⟨not_subsingleton_iff_nontrivial.mp (fun s ↦ h.out (c.zero S s)),fun f n ↦ ?_⟩
  exact (LinearMap.injective_iff_surjective (f := f.restrictScalars k)).mpr (h.epi d c h.mem f n)

def brickSetoid (k A : Type u) [Field k] [Ring A] [Algebra k A] :
    Setoid {X : Obj k A // Brick A X.V} :=
  ⟨fun X Y ↦ Nonempty (X.val.V ≃ₗ[A] Y.val.V),
    fun _ ↦ ⟨LinearEquiv.refl A _⟩,fun ⟨e⟩ ↦ ⟨e.symm⟩,fun ⟨e⟩ ⟨g⟩ ↦ ⟨e.trans g⟩⟩

abbrev Bricks (k A : Type u) [Field k] [Ring A] [Algebra k A] := Quotient (brickSetoid k A)

theorem finite_bricks (h : BrickFinite k A) : Finite (Bricks k A) := by
  apply Finite.of_not_infinite
  intro inf
  let f := Infinite.natEmbedding (Bricks k A)
  obtain ⟨i,j,n,e⟩ := h (fun i ↦ (f i).out.val) (fun i ↦ (f i).out.property)
  apply n
  apply f.injective
  exact (Quotient.out_eq (f i)).symm.trans ((Quotient.sound e).trans (Quotient.out_eq (f j)))

def traceBricks (C : Set (Obj k A)) : Set (Bricks k A) := {b | b.out.val ∈ C}

theorem Torsion.le_of_trace (d : Torsion D) (c : Torsion C)
    (le : traceBricks D ⊆ traceBricks C) : D ⊆ C := by
  by_contra bad
  obtain ⟨S,h⟩ := least_diff bad
  let i : Bricks k A := Quotient.mk _ ⟨S,h.brick d c⟩
  obtain ⟨e⟩ : Nonempty (i.out.val.V ≃ₗ[A] S.V) := Quotient.exact (Quotient.out_eq i)
  have m : i ∈ traceBricks D :=
    d.quotient (X := S) (Y := i.out.val) e.symm.toLinearMap e.symm.surjective h.mem
  exact h.out (c.quotient (X := i.out.val) e.toLinearMap e.surjective (le m))

theorem torsion_finite (h : BrickFinite k A) : {C : Set (Obj k A) | Torsion C}.Finite := by
  classical
  have := finite_bricks h
  let _ := Fintype.ofFinite (Bricks k A)
  change Finite {C : Set (Obj k A) // Torsion C}
  apply Finite.of_injective (fun C ↦ traceBricks C.val)
  rintro ⟨C,c⟩ ⟨D,d⟩ e
  change traceBricks C = traceBricks D at e
  exact Subtype.ext (Set.Subset.antisymm (Torsion.le_of_trace c d e.le)
    (Torsion.le_of_trace d c e.ge))

end LiftingProblem.BT3.FinitePart
