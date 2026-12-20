module
public import LiftingProblem.BT3WallElimination

/-! # A4. The torsion sequence at the first cover -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C D : Set (Obj k A)} {X Y S : Obj k A}

theorem Torsion.preimage (t : Torsion C) {U : Submodule A X.V}
    (m : X.sub U ∈ C) (V : Submodule A (X.quot U).V) (v : (X.quot U).sub V ∈ C) :
    X.sub (V.comap U.mkQ) ∈ C := by
  let R := V.comap U.mkQ
  let f := (U.mkQ.comp R.subtype).codRestrict V (fun x ↦ x.property)
  apply t.extend (X := X.sub R) (Y := (X.quot U).sub V) f _ _ v
  · rintro ⟨z,hz⟩
    obtain ⟨x,rfl⟩ := U.mkQ_surjective z
    exact ⟨⟨x,hz⟩,rfl⟩
  · let i := U.subtype.codRestrict R (fun x ↦ show U.mkQ x.val ∈ V by
      rw [show U.mkQ x.val = 0 from (Submodule.Quotient.mk_eq_zero _).mpr x.property]
      exact V.zero_mem)
    let j := i.codRestrict (ker f) (fun x ↦ mem_ker.mpr
      (Subtype.ext ((Submodule.Quotient.mk_eq_zero _).mpr x.property)))
    refine t.quotient (X := X.sub U) j ?_ m
    rintro ⟨⟨x,hx⟩,hx'⟩
    have hz : f ⟨x,hx⟩ = 0 := hx'
    exact ⟨⟨x,(Submodule.Quotient.mk_eq_zero U).mp (congrArg Subtype.val hz)⟩,rfl⟩

theorem Torsion.sequence (t : Torsion C) (X : Obj k A) :
    ∃ U : Submodule A X.V, X.sub U ∈ C ∧ Orth C (X.quot U) := by
  classical
  let q := fun d ↦ ∃ U : Submodule A X.V, X.sub U ∈ C ∧ (X.sub U).dim = d
  have e : q (Nat.findGreatest q X.dim) :=
    Nat.findGreatest_spec (m := (X.sub ⊥).dim) (Submodule.finrank_le
      ((⊥ : Submodule A X.V).restrictScalars k))
      ⟨⊥,t.zero _ (inferInstanceAs (Subsingleton (↥(⊥ : Submodule A X.V)))),rfl⟩
  obtain ⟨U,m,r⟩ := e
  refine ⟨U,m,fun Y a g ↦ ?_⟩
  let V := range g
  let R := V.comap U.mkQ
  have h := t.preimage m V (t.image a g)
  have le : (X.sub R).dim ≤ (X.sub U).dim :=
    (Nat.le_findGreatest (P := q) (n := X.dim) (m := (X.sub R).dim)
      (Submodule.finrank_le (R.restrictScalars k)) ⟨_,h,rfl⟩).trans r.ge
  have sub : U.restrictScalars k ≤ R.restrictScalars k := by
    intro x hx
    change U.mkQ x ∈ V
    rw [show U.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hx]
    exact V.zero_mem
  have eq := Submodule.eq_of_le_of_finrank_le sub le
  exact LinearMap.ext fun y ↦ by
    obtain ⟨x,hx⟩ := U.mkQ_surjective (g y)
    have xr : x ∈ R.restrictScalars k := show U.mkQ x ∈ range g from ⟨y,hx.symm⟩
    rw [← eq] at xr
    exact hx.symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr xr)

theorem Orth.unique {U V : Submodule A X.V} (m : X.sub U ∈ C)
    (o : Orth C (X.quot V)) : U ≤ V := fun x hx ↦
  (Submodule.Quotient.mk_eq_zero V).mp
    (DFunLike.congr_fun (o _ m (V.mkQ.comp U.subtype)) (⟨x,hx⟩ : U))

theorem First.sequence (h : First C D) (m : X ∈ D) :
    ∃ U : Submodule A X.V, X.sub U ∈ C ∧ X.quot U ∈ Wall C D := by
  obtain ⟨U,a,o⟩ := h.c.sequence X
  exact ⟨U,a,h.d.quotient (X := X) U.mkQ U.mkQ_surjective m,o⟩

theorem First.finite_wall [Infinite k] [Module.Finite k A] (h : First C D)
    (b : BrickFinite k A) (no : Discrete k A) : ¬ InfiniteType (Wall C D) := by
  obtain ⟨S,s⟩ := h.label
  obtain ⟨P,p,c⟩ := (h.wide s).exists_cover b (show S ∈ Wall C D from ⟨s.mem,h.orth s⟩)
  exact Cover.wall_finite h s c no

end LiftingProblem.BT3.FinitePart
