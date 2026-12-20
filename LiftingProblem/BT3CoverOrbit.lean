module
public import LiftingProblem.BT3CoverRadical

/-! # A3. Transport of maps out of the radical -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C D : Set (Obj k A)} {X Y S : Obj k A}
variable {P : Obj k A} {p : P.V →ₗ[A] S.V}
namespace Cover
variable (h : First C D) (s : LeastDiff D C S) (c : Cover (Wall C D) P S p)

abbrev HomRad {P S : Obj k A} (p : P.V →ₗ[A] S.V) := ↥(ker p) →ₗ[A] S.V

def ideal (f : HomRad (P := P) (S := S) p) : Submodule A P.V :=
  (ker f).map (ker p).subtype

include h s c
theorem quotient_mem (f : HomRad p) : P.quot (ideal f) ∈ Wall C D := by
  have w := h.wall_kernel s (h.wall_kernel s c.src c.tgt p) c.tgt f
  have a := h.wall_cokernel s w c.src ((ker p).subtype.comp (ker f).subtype)
  have eq : range ((ker p).subtype.comp (ker f).subtype) = ideal f := by
    rw [range_comp,Submodule.range_subtype]; rfl
  exact (congrArg (fun U ↦ P.quot U ∈ Wall C D) eq).mp a

theorem transport {f g : HomRad p} (nf : f ≠ 0)
    (e : (P.quot (ideal f)).V ≃ₗ[A] (P.quot (ideal g)).V) :
    ∃ (a : P.V ≃ₗ[A] P.V) (b : S.V ≃ₗ[A] S.V),
      g.comp (radMap h s c a.toLinearMap) = b.toLinearMap.comp f := by
  obtain ⟨u,hu⟩ := c.proj c.src (quotient_mem h s c g) (ideal g).mkQ
    (ideal g).mkQ_surjective (e.toLinearMap.comp (ideal f).mkQ)
  have rel (x) : (ideal g).mkQ (u x) = e ((ideal f).mkQ x) := DFunLike.congr_fun hu x
  have eq (x) : u x ∈ ideal g ↔ x ∈ ideal f := by
    rw [← Submodule.Quotient.mk_eq_zero,← Submodule.Quotient.mk_eq_zero]
    change (ideal g).mkQ (u x) = 0 ↔ (ideal f).mkQ x = 0
    exact ⟨fun z ↦ e.injective (((rel x).symm.trans z).trans (map_zero e).symm),
      fun z ↦ (rel x).trans ((congrArg e z).trans (map_zero e))⟩
  have su : Surjective u := by
    apply c.essential c.src
    intro y
    obtain ⟨v,hv⟩ := c.onto y
    obtain ⟨w,hw⟩ := e.surjective ((ideal g).mkQ v)
    obtain ⟨x,ex⟩ := (ideal f).mkQ_surjective w
    have m : u x - v ∈ ideal g :=
      (Submodule.Quotient.eq _).mp ((rel x).trans ((congrArg e ex).trans hw))
    obtain ⟨z,_,hz⟩ := m
    have t : u x - v ∈ ker p := hz ▸ z.property
    exact ⟨x,(sub_eq_zero.mp ((map_sub p _ _).symm.trans (mem_ker.mp t))).trans hv⟩
  let a := LinearEquiv.ofBijective u
    ⟨(LinearMap.injective_iff_surjective (f := u.restrictScalars k)).mpr su,su⟩
  let l := g.comp (radMap h s c a.toLinearMap)
  have kl : ker f = ker l := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,ey⟩ := (eq x.val).mpr ⟨x,hx,rfl⟩
      change radMap h s c a.toLinearMap x ∈ ker g
      exact (show y = radMap h s c a.toLinearMap x from Subtype.ext ey) ▸ hy
    · intro hx
      obtain ⟨y,hy,ey⟩ := (eq x.val).mp ⟨radMap h s c a.toLinearMap x,hx,rfl⟩
      exact (show y = x from Subtype.ext ey) ▸ hy
  have m := (h.wall_kernel s c.src c.tgt p).1
  let ef := f.quotKerEquivOfSurjective (s.epi h.d h.c m f nf)
  let el := l.quotKerEquivOfSurjective (s.epi h.d h.c m l
    (fun z ↦ nf (ker_eq_top.mp (kl.trans (ker_eq_top.mpr z)))))
  let b := ef.symm.trans ((Submodule.quotEquivOfEq _ _ kl).trans el)
  refine ⟨a,b,LinearMap.ext fun x ↦ ?_⟩
  change l x = el ((Submodule.quotEquivOfEq _ _ kl) (ef.symm (ef ((ker f).mkQ x))))
  rw [ef.symm_apply_apply]
  rfl

end Cover
end LiftingProblem.BT3.FinitePart
