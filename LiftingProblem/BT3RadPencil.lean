module
public import LiftingProblem.BT3CoverOrbit

/-! # A3. The pencil on maps out of the radical -/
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

def tangent (f g : HomRad p) :
    (Module.End A S.V × Module.End A P.V) →ₗ[k] HomRad p where
  toFun x := x.1.comp f - g.comp (radMap h s c x.2)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    have e : radMap h s c (x+y).2 z = radMap h s c x.2 z + radMap h s c y.2 z :=
      Subtype.ext rfl
    change (x.1 (f z) + y.1 (f z)) - g (radMap h s c (x+y).2 z) = _ - _ + (_ - _)
    rw [e,map_add]
    simp only [LinearMap.comp_apply]
    abel
  map_smul' t x := by
    apply LinearMap.ext
    intro z
    have e : radMap h s c (t • x).2 z = t • radMap h s c x.2 z := Subtype.ext rfl
    change t • x.1 (f z) - g (radMap h s c (t • x).2 z) =
      t • (x.1 (f z) - g (radMap h s c x.2 z))
    rw [e,LinearMap.map_smul_of_tower,smul_sub]

theorem mixed {f g : HomRad p} (nf : f ≠ 0)
    (e : (P.quot (ideal f)).V ≃ₗ[A] (P.quot (ideal g)).V) :
    finrank k (range (tangent h s c f g)) ≤ finrank k (range (tangent h s c f f)) := by
  obtain ⟨a,b,r⟩ := transport h s c nf e
  let L : HomRad p →ₗ[k] HomRad p := {
    toFun := fun t ↦ b.toLinearMap.comp t
    map_add' := fun _ _ ↦ LinearMap.comp_add _ _ _
    map_smul' := fun _ _ ↦ LinearMap.comp_smul _ _ _ }
  apply le_trans _ (Submodule.finrank_map_le L (range (tangent h s c f f)))
  apply Submodule.finrank_mono
  rintro _ ⟨⟨u,v⟩,rfl⟩
  let y := (b.symm.toLinearMap.comp u,a.symm.toLinearMap.comp v)
  refine ⟨_,mem_range_self (tangent h s c f f) y,LinearMap.ext fun z ↦ ?_⟩
  change b (b.symm (u (f z)) - f (radMap h s c y.2 z)) = u (f z) - g (radMap h s c v z)
  have eq : b (f (radMap h s c y.2 z)) = g (radMap h s c v z) := by
    have t : radMap h s c a.toLinearMap (radMap h s c y.2 z) = radMap h s c v z :=
      Subtype.ext (a.apply_symm_apply _)
    exact (DFunLike.congr_fun r _).symm.trans (congrArg g t)
  rw [map_sub,b.apply_symm_apply,eq]

theorem line_eq (f v : HomRad p) (t u : k) :
    tangent h s c (f + t • v) (f + u • v) =
      tangent h s c f f + t • tangent h s c v 0 + u • tangent h s c 0 v := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  change x.1 (f y + t • v y) - (f (radMap h s c x.2 y) + u • v (radMap h s c x.2 y)) =
    (x.1 (f y) - f (radMap h s c x.2 y)) + t • (x.1 (v y) - 0) +
      u • (x.1 0 - v (radMap h s c x.2 y))
  rw [map_add,LinearMap.map_smul_of_tower,sub_zero,map_zero,zero_sub,smul_neg]
  abel

theorem tangent_hits [Infinite k] (no : Discrete k A) (f v : HomRad p)
    (maxi : ∀ g, finrank k (range (tangent h s c g g)) ≤ finrank k (range (tangent h s c f f))) :
    v ∈ range (tangent h s c f f) := by
  classical
  by_cases n : ∃ t : k, f + t • v = 0
  · obtain ⟨t,eq⟩ := n
    by_cases z : t = 0
    · subst t
      rw [zero_smul,add_zero] at eq
      subst f
      have e : tangent h s c 0 0 = 0 := LinearMap.ext fun x ↦ LinearMap.ext fun y ↦
        (congrArg (· - (0 : S.V)) (map_zero x.1)).trans (sub_zero _)
      have le := maxi v
      rw [e,range_zero,finrank_bot] at le
      have a := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero le))
      have ev : tangent h s c v v (LinearMap.id,0) = v := by
        apply LinearMap.ext
        intro y
        change v y - v (radMap h s c 0 y) = v y
        rw [show radMap h s c 0 y = 0 from Subtype.ext rfl,map_zero,sub_zero]
      rw [a,LinearMap.zero_apply] at ev
      exact ev ▸ Submodule.zero_mem _
    · have m : f ∈ range (tangent h s c f f) := by
        refine ⟨(LinearMap.id,0),LinearMap.ext fun y ↦ ?_⟩
        change f y - f (radMap h s c 0 y) = f y
        rw [show radMap h s c 0 y = 0 from Subtype.ext rfl,map_zero,sub_zero]
      have mv := (range (tangent h s c f f)).smul_mem t⁻¹ ((range _).neg_mem m)
      rw [← eq_neg_of_add_eq_zero_right eq,inv_smul_smul₀ z] at mv
      exact mv
  let d := Infinite.natEmbedding k
  let F := fun t : k ↦ f + t • v
  let X := fun i ↦ P.quot (ideal (F (d i)))
  have rep : ∃ e : ℕ ↪ ℕ, ∀ i j, Nonempty ((X (e i)).V ≃ₗ[A] (X (e j)).V) := by
    apply (homogeneous A (fun i ↦ (X i).V)).resolve_right
    rintro ⟨e,he⟩
    refine no P.dim ⟨fun i ↦ (X (e i)).V,fun _ ↦ inferInstance,fun _ ↦ inferInstance,
      fun _ ↦ inferInstance,fun _ ↦ inferInstance,fun _ ↦ inferInstance,fun i ↦ ?_,he⟩
    exact (Nat.le_add_right _ _).trans (P.dim_quot (ideal (F (d (e i))))).le
  obtain ⟨e,he⟩ := rep
  apply pencil_absorb _ (tangent h s c v 0) (tangent h s c 0 v) _ (e.trans d)
  intro i j ne
  rw [← line_eq]
  refine ⟨(mixed h s c (fun eq ↦ n ⟨_,eq⟩) (he i j).some).trans (maxi _),?_⟩
  let t := (e.trans d) i
  let u := (e.trans d) j
  have nz : t-u ≠ 0 := sub_ne_zero.mpr ((e.trans d).injective.ne ne)
  have ev : tangent h s c (F t) (F u) (LinearMap.id,LinearMap.id) = (t-u) • v := by
    refine LinearMap.ext fun x ↦ ?_
    change (f x + t • v x) - (f x + u • v x) = (t-u) • v x
    rw [sub_smul]
    abel
  exact ⟨(t-u)⁻¹ • (LinearMap.id,LinearMap.id),by rw [map_smul,ev,inv_smul_smul₀ nz]⟩

theorem tangent_surjective [Infinite k] (no : Discrete k A) :
    ∃ f, Surjective (tangent h s c f f) := by
  classical
  let r := fun f ↦ finrank k (range (tangent h s c f f))
  let q := fun d ↦ ∃ f, r f = d
  let N := finrank k (Module.End A S.V × Module.End A P.V)
  have m : q (Nat.findGreatest q N) :=
    Nat.findGreatest_spec (m := r 0) (finrank_range_le _) ⟨0,rfl⟩
  obtain ⟨f,hf⟩ := m
  exact ⟨f,fun v ↦ tangent_hits h s c no f v fun g ↦
    (Nat.le_findGreatest (P := q) (n := N) (finrank_range_le _) ⟨g,rfl⟩).trans hf.ge⟩

end Cover
end LiftingProblem.BT3.FinitePart
