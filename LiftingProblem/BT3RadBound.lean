module
public import LiftingProblem.BT3RadPencil

/-! # A3. The radical has at most one simple quotient up to automorphisms -/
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
theorem strict_bound [Infinite k] (no : Discrete k A) :
    finrank k (HomRad p) < finrank k (Module.End A S.V) + finrank k (Module.End A S.V) := by
  obtain ⟨f,ef⟩ := tangent_surjective h s c no
  let T := tangent h s c f f
  let L : (Module.End A S.V × Module.End A P.V) →ₗ[k]
      (Module.End A S.V × (P.V →ₗ[A] S.V)) :=
    { toFun := fun x ↦ (x.1,p.comp x.2)
      map_add' := fun x y ↦ Prod.ext rfl (LinearMap.comp_add _ _ _)
      map_smul' := fun t x ↦ Prod.ext rfl (LinearMap.comp_smul _ _ _) }
  have le : ker L ≤ ker T := by
    rintro ⟨a,u⟩ m
    have z : (a,p.comp u) = (0,0) := mem_ker.mp m
    change a.comp f - f.comp (radMap h s c u) = 0
    rw [(Prod.mk.inj z).1,annihilate h s c _ _ (Prod.mk.inj z).2,zero_comp,sub_zero]
  have ne : ¬ ker T ≤ ker L := by
    intro bad
    have m : (LinearMap.id,LinearMap.id) ∈ ker T :=
      mem_ker.mpr (LinearMap.ext fun x ↦ sub_self (f x))
    have eq : (LinearMap.id : Module.End A S.V) = 0 := congrArg Prod.fst (mem_ker.mp (bad m))
    have : Nontrivial S.V := (s.brick h.d h.c).1
    obtain ⟨x,n⟩ := exists_ne (0 : S.V)
    exact n (DFunLike.congr_fun eq x)
  have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge le ne)
  have a := T.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (show Surjective T from ef),finrank_top] at a
  have b := L.finrank_range_add_finrank_ker
  have d : finrank k (range L) ≤ finrank k (Module.End A S.V × (P.V →ₗ[A] S.V)) :=
    Submodule.finrank_le _
  rw [finrank_prod] at d
  have v := lin_dim h s c
  omega

theorem cyclic [Infinite k] (no : Discrete k A) {f : HomRad p} (nf : f ≠ 0)
    (g : HomRad p) : ∃ a : Module.End A S.V, g = a.comp f := by
  by_contra bad
  let L : (Module.End A S.V × Module.End A S.V) →ₗ[k] HomRad p :=
    { toFun := fun x ↦ x.1.comp f - x.2.comp g
      map_add' := fun x y ↦ by
        change (x.1+y.1).comp f - (x.2+y.2).comp g = _ - _ + (_ - _)
        rw [LinearMap.add_comp,LinearMap.add_comp]
        abel
      map_smul' := fun t x ↦ by
        change (t • x.1).comp f - (t • x.2).comp g = t • (x.1.comp f - x.2.comp g)
        rw [LinearMap.smul_comp,LinearMap.smul_comp,smul_sub] }
  have inj : Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    rintro ⟨u,v⟩ m
    have eq : u.comp f = v.comp g := sub_eq_zero.mp (mem_ker.mp m)
    by_cases z : v = 0
    · subst v
      have sur := s.epi h.d h.c (h.wall_kernel s c.src c.tgt p).1 f nf
      have e : u = 0 := LinearMap.ext fun y ↦ by
        obtain ⟨x,rfl⟩ := sur y
        exact DFunLike.congr_fun eq x
      exact (Submodule.mem_bot _).mpr (Prod.ext e rfl)
    · have iv := (s.brick h.d h.c).2 v z
      let b := LinearEquiv.ofBijective v ⟨iv,
        (LinearMap.injective_iff_surjective (f := v.restrictScalars k)).mp iv⟩
      exact (bad ⟨b.symm.toLinearMap.comp u,LinearMap.ext fun x ↦
        iv ((DFunLike.congr_fun eq x).symm.trans (b.apply_symm_apply _).symm)⟩).elim
  have : Module.Finite k (HomRad p) := Obj.finiteHom (P.sub (ker p)) S
  have l := finrank_le_finrank_of_injective inj
  rw [finrank_prod] at l
  exact (strict_bound h s c no).not_ge l

end Cover
end LiftingProblem.BT3.FinitePart
