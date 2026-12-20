module
public import LiftingProblem.BT3Wall

/-! # A2. Closure under kernels and cokernels -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C D : Set (Obj k A)} {X Y S : Obj k A}

theorem First.ker_in {X : Obj k A} (h : First C D) (s : LeastDiff D C S)
    (m : X ∈ D) (w : Y ∈ Wall C D) (f : X.V →ₗ[A] Y.V) : X.sub (ker f) ∈ D := by
  induction h.filtered s w generalizing X with
  | zero Z z => exact h.d.zero_kernel (Y := Z) m f (Subsingleton.elim _ _)
  | step Z p _ l ih =>
    let U := ker (p.comp f)
    let g := (f.comp U.subtype).codRestrict (ker p) (fun x ↦ x.property)
    have a := ih (X := X.sub U) (h.kernel s m (p.comp f)) (h.wall_of_filtered s l) g
    let t := (U.subtype.comp (ker g).subtype).codRestrict (ker f)
      (fun x ↦ mem_ker.mpr (congrArg Subtype.val (mem_ker.mp x.property)))
    refine h.d.quotient (X := (X.sub U).sub (ker g)) t ?_ a
    rintro ⟨x,hx⟩
    exact ⟨⟨⟨x,ker_le_ker_comp f p hx⟩,mem_ker.mpr (Subtype.ext (mem_ker.mp hx))⟩,rfl⟩

theorem First.wall_kernel (h : First C D) (s : LeastDiff D C S)
    (a : X ∈ Wall C D) (w : Y ∈ Wall C D) (f : X.V →ₗ[A] Y.V) :
    X.sub (ker f) ∈ Wall C D :=
  ⟨h.ker_in s a.1 w f,a.2.sub _⟩

theorem Orth.factor {Z : Obj k A} (f : X.V →ₗ[A] Y.V) (o : Orth C (X.quot (ker f)))
    (z : Z ∈ C) (g : Z.V →ₗ[A] Y.V) (l : range g ≤ range f) : g = 0 := by
  let j := g.codRestrict (range f) (fun x ↦ l (mem_range_self g x))
  let e := f.quotKerEquivRange
  have a := o Z z (e.symm.toLinearMap.comp j)
  apply LinearMap.ext
  intro x
  have eq : e.symm (j x) = 0 := DFunLike.congr_fun a x
  exact congrArg Subtype.val (e.symm.injective (eq.trans (map_zero e.symm).symm))

theorem First.wall_quot {Y : Obj k A} (h : First C D) (s : LeastDiff D C S)
    (w : Y ∈ Wall C D) (I : Submodule A Y.V) (i : Y.sub I ∈ D) :
    Y.quot I ∈ Wall C D := by
  refine ⟨h.d.quotient (X := Y) I.mkQ I.mkQ_surjective w.1,?_⟩
  rcases subsingleton_or_nontrivial Y.V with z | n
  · have : Subsingleton (Y.quot I).V := I.mkQ_surjective.subsingleton
    exact fun _ _ _ ↦ Subsingleton.elim _ _
  obtain ⟨p,_,b,lt⟩ := h.wall_epi s w n
  let r := p.comp I.subtype
  let f := I.mkQ.comp (ker p).subtype
  have a : (Y.sub (ker p)).sub (ker f) ∈ D := by
    let j := (I.subtype.comp (ker r).subtype).codRestrict (ker p) (fun x ↦ x.property)
    let t := j.codRestrict (ker f) (fun x ↦
      (Submodule.Quotient.mk_eq_zero I).mpr x.val.property)
    refine h.d.quotient (X := (Y.sub I).sub (ker r)) t ?_ (h.kernel s i r)
    rintro ⟨⟨x,hx⟩,hy⟩
    exact ⟨⟨⟨x,(Submodule.Quotient.mk_eq_zero I).mp hy⟩,hx⟩,rfl⟩
  have o := (h.wall_quot s b (ker f) a).2
  intro Z m g
  apply Orth.factor (X := Y.sub (ker p)) (Y := Y.quot I) f o m g
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,ey⟩ := I.mkQ_surjective (g x)
  by_cases e : r = 0
  · have l : I ≤ ker p := fun u hu ↦ mem_ker.mpr (DFunLike.congr_fun e (⟨u,hu⟩ : I))
    let q := I.liftQ p l
    have eq : q (g x) = 0 := DFunLike.congr_fun (h.orth s Z m (q.comp g)) x
    rw [← ey] at eq
    exact ⟨⟨y,eq⟩,ey⟩
  · obtain ⟨u,hu⟩ := s.epi h.d h.c i r e (p y)
    refine ⟨⟨y-u.val,mem_ker.mpr (by rw [map_sub,show p u.val = p y from hu,sub_self])⟩,?_⟩
    change I.mkQ (y-u.val) = _
    rw [map_sub,show I.mkQ u.val = 0 from (Submodule.Quotient.mk_eq_zero I).mpr u.property,
      sub_zero,ey]
termination_by Y.dim

theorem First.wall_cokernel (h : First C D) (s : LeastDiff D C S)
    (a : X ∈ Wall C D) (w : Y ∈ Wall C D) (f : X.V →ₗ[A] Y.V) :
    Y.quot (range f) ∈ Wall C D :=
  h.wall_quot s w _ (h.d.image a.1 f)

end LiftingProblem.BT3.FinitePart

