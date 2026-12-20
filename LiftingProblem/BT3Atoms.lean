module
public import LiftingProblem.BT3Feasible

/-! # A1. Split the source; split the target along its successive images -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

def Obj.sub (X : Obj k A) (W : Submodule A X.V) : Obj k A where
  V := W
  fin := inferInstanceAs (Module.Finite k (W.restrictScalars k))

namespace Ends
variable {I : Ideal A} {P Q : Ends k A}

theorem split_image (hx : Killed I P.X) (f : cycles k A P.X.V P.Y.V)
    (U : Submodule A P.X.V) :
    ∃ W : Submodule A P.Y.V, W.restrictScalars k =
      Submodule.span k (Set.range fun t : I × U ↦ f.val t.1.val t.2.val) := by
  let s := Set.range fun t : I × U ↦ f.val t.1.val t.2.val
  let W := Submodule.span k s
  have stable (a : A) (z) (hz : z ∈ W) : a • z ∈ W := by
    refine Submodule.span_induction (s := s) (p := fun y _ ↦ a • y ∈ W) ?_
      (by rw [smul_zero]; exact W.zero_mem)
      (fun _ _ _ _ x y ↦ by rw [smul_add]; exact W.add_mem x y)
      (fun c _ _ x ↦ by rw [smul_comm a c]; exact W.smul_mem _ x) hz
    rintro _ ⟨⟨b,x⟩,rfl⟩
    apply Submodule.subset_span
    refine ⟨(⟨a*b.val,I.mul_mem_left a b.property⟩,x),?_⟩
    change f.val (a*b.val) x.val = a • f.val b.val x.val
    rw [f.property,hx b.val b.property,map_zero,add_zero]
  exact ⟨{ W.toAddSubmonoid with smul_mem' := stable },rfl⟩

def cut (P : Ends k A) (U : Submodule A P.X.V) (W : Submodule A P.Y.V) :
    Ends k A := ⟨P.X.sub U,P.Y.sub W⟩

theorem split_feasible (h : Feasible I P) [IsSemisimpleModule A P.Y.V]
    {U V : Submodule A P.X.V} (c : IsCompl U V) :
    ∃ W T : Submodule A P.Y.V, IsCompl W T ∧ Feasible I (P.cut U W) ∧ Feasible I (P.cut V T) := by
  obtain ⟨hx,hy,f,hf⟩ := h
  obtain ⟨W,hw⟩ := split_image hx f U
  obtain ⟨T,d⟩ := exists_isCompl W
  let p := W.projectionOnto T d
  let q := T.projectionOnto W d.symm
  let L := Obj.push (P.X.sub U) P.Y (P.Y.sub W) p (Obj.pull P.X (P.X.sub U) P.Y U.subtype f)
  let R := Obj.push (P.X.sub V) P.Y (P.Y.sub T) q (Obj.pull P.X (P.X.sub V) P.Y V.subtype f)
  refine ⟨W,T,d,
    ⟨fun a ha x ↦ Subtype.ext (hx a ha x.val),fun a ha y ↦ Subtype.ext (hy a ha y.val),L,?_⟩,
    ⟨fun a ha x ↦ Subtype.ext (hx a ha x.val),fun a ha y ↦ Subtype.ext (hy a ha y.val),R,?_⟩⟩
  · intro N hn y
    have le : W.restrictScalars k ≤ N.comap (p.restrictScalars k) :=
      hw.le.trans (Submodule.span_le.mpr fun _ ⟨u,e⟩ ↦ e ▸ hn _ u.1.property u.2)
    have m : p y.val ∈ N := le y.property
    exact (show p y.val = y from Submodule.projectionOnto_apply_left d y) ▸ m
  · intro N hn y
    have mem (a : A) (ha : a ∈ I) (x : P.X.V) : q (f.val a x) ∈ N := by
      obtain ⟨⟨u,v⟩,e⟩ := (U.prodEquivOfIsCompl V c).surjective x
      change u.val + v.val = x at e
      have z : f.val a u.val ∈ W := hw.ge (Submodule.subset_span ⟨(⟨a,ha⟩,u),rfl⟩)
      rw [← e,map_add,map_add,show q (f.val a u.val) = 0 from
        Submodule.projectionOnto_apply_of_mem_right d.symm z,zero_add]
      exact hn _ ha v
    have m : q y.val ∈ N := hf (N.comap (q.restrictScalars k)) mem y.val
    exact (show q y.val = y from Submodule.projectionOnto_apply_left d.symm y) ▸ m


def Atom (I : Ideal A) (P : Ends k A) := Feasible I P ∧ Indecomposable A P.X.V

theorem induction_feasible {C : Ends k A → Prop}
    (zero : ∀ R, R.size = 0 → C R)
    (atom : ∀ R, Atom I R → C R)
    (sum : ∀ R S T, R.Iso (S.sum T) → C S → C T → C R)
    (h : Feasible I P) [IsSemisimpleModule A P.Y.V] : C P := by
  let D := fun d ↦ ∀ R : Ends k A, R.X.dim = d → Feasible I R →
    IsSemisimpleModule A R.Y.V → C R
  have all (d : ℕ) : D d := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro R eq g ss
      cases subsingleton_or_nontrivial R.X.V with
      | inl hz =>
        obtain ⟨_,_,f,hf⟩ := g
        have sy : Subsingleton R.Y.V := subsingleton_of_forall_eq 0 fun y ↦
          (Submodule.mem_bot k).mp (hf ⊥ (fun a _ x ↦ by
            rw [Subsingleton.elim x 0,map_zero]
            exact Submodule.zero_mem _) y)
        exact zero R (congrArg₂ Nat.add (Module.finrank_zero_iff.mpr hz)
          (Module.finrank_zero_iff.mpr sy))
      | inr nt =>
        by_cases ix : Indecomposable A R.X.V
        · exact atom R ⟨g,ix⟩
        have ex : ∃ U V : Submodule A R.X.V, IsCompl U V ∧ U ≠ ⊥ ∧ V ≠ ⊥ :=
          Classical.byContradiction fun bad ↦ ix ⟨nt,fun U V c ↦
            or_iff_not_imp_left.mpr fun a ↦ Classical.byContradiction fun b ↦ bad ⟨U,V,c,a,b⟩⟩
        obtain ⟨U,V,c,u,v⟩ := ex
        obtain ⟨W,T,l,w,t⟩ := split_feasible g c
        exact sum R (R.cut U W) (R.cut V T)
          ⟨⟨(U.prodEquivOfIsCompl V c).symm⟩,⟨(W.prodEquivOfIsCompl T l).symm⟩⟩
          (ih _ ((smaller (k := k) c v).trans_eq eq) _ rfl w
            (inferInstanceAs (IsSemisimpleModule A W)))
          (ih _ ((smaller (k := k) c.symm u).trans_eq eq) _ rfl t
            (inferInstanceAs (IsSemisimpleModule A T)))
  exact all _ P rfl h inferInstance

open TensorProduct

theorem target_bound [Module.Finite k A] (h : Feasible I P) :
    P.Y.dim ≤ finrank k I * P.X.dim := by
  obtain ⟨_,_,f,hf⟩ := h
  let l : I ⊗[k] P.X.V →ₗ[k] P.Y.V :=
    TensorProduct.lift (f.val.comp (I.restrictScalars k).subtype)
  have surj : Function.Surjective l :=
    hf (range l) (fun a ha x ↦ ⟨(⟨a,ha⟩ : I) ⊗ₜ[k] x,rfl⟩)
  have : Module.Finite k I := inferInstanceAs (Module.Finite k (I.restrictScalars k))
  exact (finrank_le_finrank_of_surjective surj).trans_eq
    (Module.finrank_tensorProduct (R := k) (M := I) (M' := P.X.V))

end Ends
end LiftingProblem.BT3.FinitePart
