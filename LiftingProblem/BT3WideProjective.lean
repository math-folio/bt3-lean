module
public import LiftingProblem.BT3Wide

/-! # A3. Enough projectives and covers in a wide subcategory -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C D : Set (Obj k A)} {X Y S : Obj k A}

structure Wide (W : Set (Obj k A)) : Prop where
  zero : ∀ X : Obj k A, Subsingleton X.V → X ∈ W
  iso : ∀ {X Y : Obj k A}, X ∈ W → (X.V ≃ₗ[A] Y.V) → Y ∈ W
  ext : ∀ (X : Obj k A) (U : Submodule A X.V), X.sub U ∈ W → X.quot U ∈ W → X ∈ W
  kernel : ∀ {X Y : Obj k A}, X ∈ W → Y ∈ W → ∀ f : X.V →ₗ[A] Y.V, X.sub (ker f) ∈ W
  coker : ∀ {X Y : Obj k A}, X ∈ W → Y ∈ W → ∀ f : X.V →ₗ[A] Y.V, Y.quot (range f) ∈ W

theorem First.wide (h : First C D) (s : LeastDiff D C S) : Wide (Wall C D) := by
  refine ⟨fun X z ↦ ⟨h.d.zero X z,fun _ _ _ ↦ Subsingleton.elim _ _⟩,?_,?_,
    fun a b f ↦ h.wall_kernel s a b f,fun a b f ↦ h.wall_cokernel s a b f⟩
  · intro X Y a e
    refine ⟨h.d.quotient e.toLinearMap e.surjective a.1,fun Z m f ↦ ?_⟩
    exact LinearMap.ext fun x ↦ e.symm.injective
      ((DFunLike.congr_fun (a.2 Z m (e.symm.toLinearMap.comp f)) x).trans (map_zero e.symm).symm)
  · intro X U a b
    refine ⟨h.d.ext X U a.1 b.1,fun Z m f ↦ ?_⟩
    let g := f.codRestrict U (fun x ↦ (Submodule.Quotient.mk_eq_zero U).mp
      (DFunLike.congr_fun (b.2 Z m (U.mkQ.comp f)) x))
    exact LinearMap.ext fun x ↦ congrArg Subtype.val (DFunLike.congr_fun (a.2 Z m g) x)

variable {W : Set (Obj k A)} {P : Obj k A}

def RelProj (W : Set (Obj k A)) (P : Obj k A) : Prop :=
  ∀ {X Y : Obj k A}, X ∈ W → Y ∈ W → ∀ f : X.V →ₗ[A] Y.V, Surjective f →
    ∀ g : P.V →ₗ[A] Y.V, ∃ l : P.V →ₗ[A] X.V, f.comp l = g

/-- Demonet–Iyama–Jasso, arXiv:1503.00285v6, Theorem 4.2 (apply to the opposite
algebra), and Buan–Marsh, A category of wide subcategories, Theorem 0.1 (a,b).
Only enough projectives is used from the equivalence to a module category:
a finite free module maps onto the object corresponding to S. -/
axiom Literature.wide_projectives [Module.Finite k A]
    (b : BrickFinite k A) (w : Wide W) (m : S ∈ W) :
    ∃ P : Obj k A, P ∈ W ∧ RelProj W P ∧ ∃ p : P.V →ₗ[A] S.V, Surjective p

structure Cover (W : Set (Obj k A)) (P S : Obj k A) (p : P.V →ₗ[A] S.V) : Prop where
  src : P ∈ W
  tgt : S ∈ W
  proj : RelProj W P
  onto : Surjective p
  essential : ∀ {X : Obj k A}, X ∈ W → ∀ f : X.V →ₗ[A] P.V, Surjective (p.comp f) → Surjective f

theorem Wide.image (w : Wide W) (a : X ∈ W) (b : Y ∈ W) (f : X.V →ₗ[A] Y.V) :
    Y.sub (range f) ∈ W := by
  have t := w.kernel b (w.coker a b f) (range f).mkQ
  have eq : ker (range f).mkQ = range f := Submodule.ker_mkQ _
  exact (congrArg (fun U ↦ Y.sub U ∈ W) eq).mp t

theorem RelProj.retract (h : RelProj W P) (i : X.V →ₗ[A] P.V) (r : P.V →ₗ[A] X.V)
    (e : r.comp i = LinearMap.id) : RelProj W X := by
  intro Y Z a b f s g
  obtain ⟨l,hl⟩ := h a b f s (g.comp r)
  exact ⟨l.comp i,by rw [← LinearMap.comp_assoc,hl,LinearMap.comp_assoc,e,LinearMap.comp_id]⟩

theorem Wide.cover_of_projective (w : Wide W) (m : S ∈ W) (a : P ∈ W)
    (b : RelProj W P) (q : P.V →ₗ[A] S.V) (e : Surjective q) :
    ∃ (X : Obj k A) (p : X.V →ₗ[A] S.V), Cover W X S p := by
  classical
  let pred := fun d ↦ ∃ U : Submodule A P.V, P.sub U ∈ W ∧ Surjective (q.comp U.subtype) ∧
    (P.sub U).dim = d
  have ex : ∃ d, pred d := by
    have t : P.sub ⊤ ∈ W := w.iso a (Submodule.topEquiv (R := A) (M := P.V)).symm
    exact ⟨_,⊤,t,fun y ↦ by obtain ⟨x,hx⟩ := e y; exact ⟨⟨x,Submodule.mem_top⟩,hx⟩,rfl⟩
  obtain ⟨U,u,o,dim⟩ := Nat.find_spec ex
  let p := q.comp U.subtype
  have ess : ∀ {Z : Obj k A}, Z ∈ W → ∀ f : Z.V →ₗ[A] U, Surjective (p.comp f) →
      Surjective f := by
    intro Z z f s
    let g := U.subtype.comp f
    have r := w.image z a g
    have ho : Surjective (q.comp (range g).subtype) := fun y ↦ by
      obtain ⟨x,hx⟩ := s y
      exact ⟨⟨_,mem_range_self g x⟩,hx⟩
    have l : U.restrictScalars k ≤ (range g).restrictScalars k := by
      have le : (range g).restrictScalars k ≤ U.restrictScalars k := by
        rintro _ ⟨x,rfl⟩
        exact (f x).property
      by_contra bad
      have lt : (P.sub (range g)).dim < (P.sub U).dim :=
        Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge le bad)
      exact Nat.find_min ex (lt.trans_eq dim) ⟨_,r,ho,rfl⟩
    intro y
    obtain ⟨x,hx⟩ := l (show y.val ∈ U.restrictScalars k from y.property)
    exact ⟨x,Subtype.ext hx⟩
  obtain ⟨r,hr⟩ := b u m p o q
  let t := r.comp U.subtype
  have st : Surjective t := ess u t (by
    intro y
    obtain ⟨x,hx⟩ := o y
    exact ⟨x,(DFunLike.congr_fun hr x.val).trans hx⟩)
  have : Module.Finite k U := inferInstanceAs (Module.Finite k (U.restrictScalars k))
  have it : Injective t := (LinearMap.injective_iff_surjective (f := t.restrictScalars k)).mpr st
  let l := LinearEquiv.ofBijective t ⟨it,st⟩
  refine ⟨P.sub U,p,u,m,b.retract U.subtype (l.symm.toLinearMap.comp r) ?_,o,ess⟩
  exact LinearMap.ext fun x ↦ l.symm_apply_apply x

theorem Wide.exists_cover [Module.Finite k A] (w : Wide W) (b : BrickFinite k A) (m : S ∈ W) :
    ∃ (P : Obj k A) (p : P.V →ₗ[A] S.V), Cover W P S p := by
  obtain ⟨_,a,r,p,e⟩ := Literature.wide_projectives b w m
  exact w.cover_of_projective m a r p e

end LiftingProblem.BT3.FinitePart
