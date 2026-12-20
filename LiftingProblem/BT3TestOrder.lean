module
public import LiftingProblem.BT3Interval

/-! # A5. Elimination in order of dimension -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C W : Set (Obj k A)} {X Y Z T U V : Obj k A}
namespace Extension
variable {B : Set (Obj k A)} {F : Family W X} {G : Family W Y} {u : X.V →ₗ[A] Y.V}

theorem small_factor (w : Wide W) (m : U ∈ W)
    (know : ∀ R ∈ W, Indecomposable A R.V → R.dim < U.dim → ∃ S ∈ B, Nonempty (R.V ≃ₗ[A] S.V))
    {c : Cycle U X} (hc : c ∈ allowed B F U)
    {T : Obj k A} (t : T ∈ W) (l : T.dim < U.dim)
    (p : U.V →ₗ[A] T.V) (q : T.V →ₗ[A] U.V) :
    Obj.pull U U X (q.comp p) c ∈ forced B F U := by
  rcases subsingleton_or_nontrivial T.V with z | n
  · have e : Obj.pull U U X (q.comp p) c = 0 := Subtype.ext
      (LinearMap.ext fun a ↦ LinearMap.ext fun x ↦ by
        change c.val a (q (p x)) = 0
        rw [Subsingleton.elim (p x) 0,map_zero,map_zero])
    exact e.symm ▸ (forced B F U).zero_mem
  by_cases b : Indecomposable A T.V
  · obtain ⟨S,d,⟨e⟩⟩ := know T t b l
    have a := mem_allowed.mp hc S d (q.comp e.symm.toLinearMap)
    have y := (forced_le.mp (le_refl (forced B F U))).2 S d (e.toLinearMap.comp p) _ a
    have eq : Obj.pull S U X (e.toLinearMap.comp p)
        (Obj.pull U S X (q.comp e.symm.toLinearMap) c) = Obj.pull U U X (q.comp p) c :=
      Subtype.ext (LinearMap.ext fun a ↦ LinearMap.ext fun x ↦
        congrArg (c.val a) (congrArg q (e.symm_apply_apply (p x))))
    exact eq ▸ y
  have ex : ∃ I J : Submodule A T.V, IsCompl I J ∧ I ≠ ⊥ ∧ J ≠ ⊥ :=
    Classical.byContradiction fun bad ↦ b ⟨n,fun I J d ↦
      or_iff_not_imp_left.mpr fun a ↦ Classical.byContradiction fun b ↦ bad ⟨I,J,d,a,b⟩⟩
  obtain ⟨I,J,d,a,b⟩ := ex
  have i := summand w t d
  have j := summand w t d.symm
  have l1 : (T.sub I).dim < T.dim := smaller (k := k) d b
  have l2 : (T.sub J).dim < T.dim := smaller (k := k) d.symm a
  let e := (I.prodEquivOfIsCompl J d).symm
  let r := ((LinearMap.fst A I J).comp e.toLinearMap).comp p
  let s := ((LinearMap.snd A I J).comp e.toLinearMap).comp p
  have h1 := small_factor w m know hc i (l1.trans l) r (q.comp I.subtype)
  have h2 := small_factor w m know hc j (l2.trans l) s (q.comp J.subtype)
  have eq : Obj.pull U U X ((q.comp I.subtype).comp r) c +
      Obj.pull U U X ((q.comp J.subtype).comp s) c = Obj.pull U U X (q.comp p) c :=
    Subtype.ext (LinearMap.ext fun a ↦ LinearMap.ext fun x ↦
      (map_add ((c.val a).comp (q.restrictScalars k)) (r x).val (s x).val).symm.trans
        (congrArg (c.val a) (congrArg q (e.symm_apply_apply (p x)))))
  exact eq ▸ (forced B F U).add_mem h1 h2
termination_by T.dim

theorem radical_zero (w : Wide W) (m : U ∈ W)
    (know : ∀ R ∈ W, Indecomposable A R.V → R.dim < U.dim → ∃ S ∈ B, Nonempty (R.V ≃ₗ[A] S.V))
    (p : Module.End A U.V) (n : ¬ IsUnit p) :
    ∀ c ∈ allowed B F U, Obj.pull U U X p c ∈ forced B F U := by
  have bad : range p ≠ ⊤ := fun e ↦ n ((Module.End.isUnit_iff _).mpr
    ⟨(LinearMap.injective_iff_surjective (f := p.restrictScalars k)).mpr (show Surjective p from range_eq_top.mp e),
      range_eq_top.mp e⟩)
  exact fun _ hc ↦ small_factor w m know hc (w.image m m p) (U.dim_sub_lt bad)
    p.rangeRestrict (range p).subtype

end Extension
end LiftingProblem.BT3.FinitePart
