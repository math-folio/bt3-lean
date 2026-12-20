module
public import LiftingProblem.BT3Cover

/-! # A2. Kernels of maps to the minimal difference -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C D : Set (Obj k A)} {X Y S : Obj k A}

theorem Torsion.extend (d : Torsion D) (f : X.V →ₗ[A] Y.V)
    (sur : Surjective f) (a : X.sub (ker f) ∈ D) (b : Y ∈ D) : X ∈ D := by
  let e := f.quotKerEquivOfSurjective sur
  exact d.ext X _ a (d.quotient (X := Y) e.symm.toLinearMap e.symm.surjective b)

theorem Torsion.zero_kernel (d : Torsion D) (m : X ∈ D) (f : X.V →ₗ[A] Y.V)
    (z : f = 0) : X.sub (ker f) ∈ D := by
  rw [ker_eq_top.mpr z]
  exact d.quotient (X := X) (Y := X.sub ⊤) (Submodule.topEquiv (R := A) (M := X.V)).symm.toLinearMap
    (Submodule.topEquiv (R := A) (M := X.V)).symm.surjective m

def Good (D : Set (Obj k A)) (S : Obj k A) :=
  {X ∈ D | ∀ f : X.V →ₗ[A] S.V, X.sub (ker f) ∈ D}

theorem Good.quotient (d : Torsion D) (m : X ∈ Good D S)
    (p : X.V →ₗ[A] Y.V) (e : Surjective p) : Y ∈ Good D S := by
  refine ⟨d.quotient p e m.1,fun f ↦ ?_⟩
  let g := (p.comp (ker (f.comp p)).subtype).codRestrict (ker f) (fun x ↦ x.property)
  refine d.quotient (X := X.sub (ker (f.comp p))) g ?_ (m.2 _)
  rintro ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := e y
  exact ⟨⟨x,hy⟩,rfl⟩

theorem Good.ext (h : First C D) (s : LeastDiff D C S)
    (U : Submodule A X.V) (a : X.sub U ∈ Good D S) (b : X.quot U ∈ Good D S) :
    X ∈ Good D S := by
  refine ⟨h.d.ext X U a.1 b.1,fun f ↦ ?_⟩
  let r := f.comp U.subtype
  let g := U.mkQ.comp (ker f).subtype
  have l : (X.sub (ker f)).sub (ker g) ∈ D := by
    let i := (U.subtype.comp (ker r).subtype).codRestrict (ker f) (fun x ↦ x.property)
    let j := i.codRestrict (ker g) (fun x ↦
      (Submodule.Quotient.mk_eq_zero U).mpr x.val.property)
    refine h.d.quotient (X := (X.sub U).sub (ker r)) j ?_ (a.2 r)
    rintro ⟨⟨x,hx⟩,hy⟩
    exact ⟨⟨⟨x,(Submodule.Quotient.mk_eq_zero U).mp hy⟩,hx⟩,rfl⟩
  by_cases z : r = 0
  · have le : U ≤ ker f := fun x hx ↦ mem_ker.mpr (DFunLike.congr_fun z (⟨x,hx⟩ : U))
    let q := U.liftQ f le
    let p := g.codRestrict (ker q) (fun x ↦ x.property)
    apply h.d.extend (X := X.sub (ker f)) (Y := (X.quot U).sub (ker q)) p _ _ (b.2 q)
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := U.mkQ_surjective y
      exact ⟨⟨x,hy⟩,rfl⟩
    · have eq : ker p = ker g := by ext x; exact Subtype.ext_iff
      exact (congrArg (fun W ↦ (X.sub (ker f)).sub W ∈ D) eq).mpr l
  · apply h.d.extend (X := X.sub (ker f)) (Y := X.quot U) g _ l b.1
    intro y
    obtain ⟨x,rfl⟩ := U.mkQ_surjective y
    obtain ⟨u,hu⟩ := s.epi h.d h.c a.1 r z (f x)
    refine ⟨⟨x-u.val,mem_ker.mpr (by rw [map_sub,show f u.val = f x from hu,sub_self])⟩,?_⟩
    change U.mkQ (x-u.val) = _
    rw [map_sub,show U.mkQ u.val = 0 from (Submodule.Quotient.mk_eq_zero U).mpr u.property,
      sub_zero]

theorem First.kernel (h : First C D) (s : LeastDiff D C S) (m : X ∈ D)
    (f : X.V →ₗ[A] S.V) : X.sub (ker f) ∈ D := by
  have t : Torsion (Good D S) := by
    refine ⟨fun Z z ↦ ⟨h.d.zero Z z,fun g ↦ h.d.zero _ ?_⟩,fun g e a ↦ Good.quotient h.d a g e,
      fun _ U a b ↦ Good.ext h s U a b⟩
    exact ⟨fun _ _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  have i : C ⊆ Good D S := fun Z a ↦
    ⟨h.le a,fun g ↦ h.d.zero_kernel (Y := S) (h.le a) g (h.orth s Z a g)⟩
  have a : S ∈ Good D S := by
    refine ⟨s.mem,fun g ↦ ?_⟩
    by_cases n : g = 0
    · exact h.d.zero_kernel (Y := S) s.mem _ n
    · rw [ker_eq_bot.mpr ((s.brick h.d h.c).2 g n)]
      exact h.d.zero _ (inferInstanceAs (Subsingleton (↥(⊥ : Submodule A S.V))))
  exact (h.cover _ t i (fun _ z ↦ z.1) (fun le ↦ s.out (le a)) m).2 f

theorem Orth.sub (o : Orth C X) (U : Submodule A X.V) : Orth C (X.sub U) :=
  fun Z m f ↦ LinearMap.ext fun z ↦ Subtype.ext (DFunLike.congr_fun
    (o Z m (U.subtype.comp f)) z)

theorem First.wall_epi (h : First C D) (s : LeastDiff D C S)
    (w : X ∈ Wall C D) (n : Nontrivial X.V) :
    ∃ f : X.V →ₗ[A] S.V, Surjective f ∧ X.sub (ker f) ∈ Wall C D ∧
      (X.sub (ker f)).dim < X.dim := by
  have out : X ∉ C := fun m ↦ by
    obtain ⟨x,nx⟩ := exists_ne (0 : X.V)
    exact nx (DFunLike.congr_fun (w.2 X m LinearMap.id) x)
  have bad : ¬ ∀ f : X.V →ₗ[A] S.V, f = 0 := mt (h.detect s w.1).mpr out
  obtain ⟨f,nf⟩ := not_forall.mp bad
  exact ⟨f,s.epi h.d h.c w.1 f nf,⟨h.kernel s w.1 f,w.2.sub _⟩,X.dim_sub_lt (mt ker_eq_top.mp nf)⟩

inductive FilteredBy (S : Obj k A) : Obj k A → Prop
  | zero (X : Obj k A) : Subsingleton X.V → FilteredBy S X
  | step (X : Obj k A) (f : X.V →ₗ[A] S.V) : Surjective f → FilteredBy S (X.sub (ker f)) → FilteredBy S X

theorem First.filtered {X : Obj k A} (h : First C D) (s : LeastDiff D C S) (w : X ∈ Wall C D) :
    FilteredBy S X := by
  rcases subsingleton_or_nontrivial X.V with n | n
  · exact .zero X n
  · obtain ⟨f,e,m,lt⟩ := h.wall_epi s w n
    exact .step X f e (First.filtered (X := X.sub (ker f)) h s m)
termination_by X.dim

theorem First.wall_of_filtered (h : First C D) (s : LeastDiff D C S) (a : FilteredBy S X) :
    X ∈ Wall C D := by
  induction a with
  | zero X z => exact ⟨h.d.zero X z,fun _ _ _ ↦ Subsingleton.elim _ _⟩
  | step X f e _ ih =>
    refine ⟨h.d.extend f e ih.1 s.mem,fun Z m g ↦ ?_⟩
    let j := g.codRestrict (ker f) (fun z ↦ mem_ker.mpr (DFunLike.congr_fun
      (h.orth s Z m (f.comp g)) z))
    exact LinearMap.ext fun z ↦ congrArg Subtype.val (DFunLike.congr_fun (ih.2 Z m j) z)

end LiftingProblem.BT3.FinitePart
