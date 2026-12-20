module
public import LiftingProblem.BT3WideProjective

/-! # A3. Maps from a projective cover to its simple quotient -/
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

include h s c

theorem vanish (f : P.V →ₗ[A] S.V) : ker p ≤ ker f := by
  by_cases z : f = 0
  · rw [ker_eq_top.mpr z]; exact le_top
  have t := h.wall_kernel s c.src c.tgt f
  have e : p.comp (ker f).subtype = 0 := by
    by_contra bad
    have sur := c.essential t (ker f).subtype (s.epi h.d h.c t.1 _ bad)
    exact z (ker_eq_top.mp ((Submodule.range_subtype _).symm.trans (range_eq_top.mpr sur)))
  have l : ker f ≤ ker p := fun x hx ↦ mem_ker.mpr
    (DFunLike.congr_fun e (⟨x,hx⟩ : ker f))
  let a := (ker f).liftQ p l
  let b := f.quotKerEquivOfSurjective (s.epi h.d h.c c.src.1 f z)
  let g := a.comp b.symm.toLinearMap
  have r (x : P.V) : g (f x) = p x := by
    change a (b.symm (b ((ker f).mkQ x))) = _
    rw [b.symm_apply_apply]
    rfl
  have : Nontrivial S.V := (s.brick h.d h.c).1
  have n : g ≠ 0 := by
    obtain ⟨y,ny⟩ := exists_ne (0 : S.V)
    obtain ⟨x,ex⟩ := c.onto y
    exact fun zz ↦ ny (ex.symm.trans ((r x).symm.trans (DFunLike.congr_fun zz _)))
  exact fun x hx ↦ mem_ker.mpr ((s.brick h.d h.c).2 g n
    ((r x).trans ((mem_ker.mp hx).trans (map_zero g).symm)))

theorem factor (f : P.V →ₗ[A] S.V) : ∃ a : Module.End A S.V, a.comp p = f := by
  let g := (ker p).liftQ f (vanish h s c f)
  let e := p.quotKerEquivOfSurjective c.onto
  refine ⟨g.comp e.symm.toLinearMap,LinearMap.ext fun x ↦ ?_⟩
  change g (e.symm (e ((ker p).mkQ x))) = _
  rw [e.symm_apply_apply]
  rfl

theorem invariant (u : Module.End A P.V) (x : ker p) : u x.val ∈ ker p :=
  vanish h s c (p.comp u) x.property

def radMap (u : Module.End A P.V) : Module.End A (ker p) :=
  (u.comp (ker p).subtype).codRestrict (ker p) (invariant h s c u)

theorem annihilate (f : ker p →ₗ[A] S.V) (u : Module.End A P.V)
    (z : p.comp u = 0) : f.comp (radMap h s c u) = 0 := by
  let v := u.codRestrict (ker p) (fun x ↦ mem_ker.mpr (DFunLike.congr_fun z x))
  exact LinearMap.ext fun x ↦ mem_ker.mp (vanish h s c (f.comp v) x.property)

theorem lin_dim : finrank k (P.V →ₗ[A] S.V) ≤ finrank k (Module.End A S.V) := by
  let f : Module.End A S.V →ₗ[k] (P.V →ₗ[A] S.V) :=
    { toFun := fun a ↦ a.comp p, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact finrank_le_finrank_of_surjective (f := f) (factor h s c)

end Cover
end LiftingProblem.BT3.FinitePart
