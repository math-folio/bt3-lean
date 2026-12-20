module

public import LiftingProblem.BT3Opposite

/-! # A summand detected by one vector, and an obstruction to sharing it -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Descent
open Module LinearMap
universe u
variable {A B k E X Y : Type u} [Ring A] [Ring B] [Field k] [Field E]
  [Algebra k A] [Algebra E B] [AddCommGroup X] [Module A X]
  [AddCommGroup Y] [Module A Y]

theorem fitting [IsArtinian A X] [IsNoetherian A X] (h : Indecomposable A X)
    (T : Module.End A X) : Function.Injective T ∨ IsNilpotent T :=
  or_iff_not_imp_left.mpr fun hn ↦
    let ⟨n,hc,hp⟩ := (T.eventually_isCompl_ker_pow_range_pow.and
      (Filter.eventually_ge_atTop 1)).exists
    have hker : ker (T ^ n) ≠ ⊥ := fun he ↦ hn fun x y hxy ↦
      (ker_eq_bot.mp he) (by rw [← Nat.sub_add_cancel hp, pow_succ, mul_apply_eq_comp,
        mul_apply_eq_comp, hxy])
    ⟨n, range_eq_bot.mp ((h.2 _ _ hc).resolve_left hker)⟩

theorem reflect_iso [Nontrivial X] (h : Indecomposable A Y)
    (f : X →ₗ[A] Y) (g : Y →ₗ[A] X) (hf : Function.Bijective (g.comp f)) :
    Nonempty (X ≃ₗ[A] Y) :=
  have inj : Function.Injective f := fun _ _ he ↦ hf.1 (congrArg g he)
  let e := LinearEquiv.ofBijective _ hf
  let p := f.comp (e.symm.toLinearMap.comp g)
  have r (x : X) : p (f x) = f x := congrArg f (e.symm_apply_apply x)
  have hi : IsIdempotentElem p := LinearMap.ext fun y ↦ r (e.symm (g y))
  have bot : p.ker = ⊥ :=
    (h.2 _ _ hi.isCompl).resolve_left fun hz ↦
      have e0 := LinearMap.range_eq_bot.mp hz
      let ⟨x,hx⟩ := exists_ne (0 : X)
      hx (inj (((r x).symm.trans (LinearMap.congr_fun e0 _)).trans (map_zero f).symm))
  have sur : Function.Surjective p := fun y ↦ ⟨y, (ker_eq_bot.mp bot) (LinearMap.congr_fun hi.eq y)⟩
  ⟨LinearEquiv.ofBijective f ⟨inj,fun y ↦
    let ⟨z,he⟩ := sur y
    ⟨e.symm (g z),he⟩⟩⟩

theorem cross [IsArtinian A X] [IsNoetherian A X] (hx : Indecomposable A X)
    (hy : Indecomposable A Y) (ne : ¬ Nonempty (X ≃ₗ[A] Y))
    (f : X →ₗ[A] Y) (g : Y →ₗ[A] X) (x : X) : g (f x) ∈ radicalImage A X :=
  haveI := hx.1
  have hr : g.comp f ∈ Ring.jacobson (Module.End A X) :=
    radical_of_left_nil fun t ↦
      (fitting hx ((t.comp g).comp f)).resolve_left fun hi ↦
        ne (reflect_iso hy f (t.comp g) ⟨hi,IsArtinian.surjective_of_injective_endomorphism _ hi⟩)
  range_le_radicalImage hr ⟨x,rfl⟩

variable (E B) (W : Submodule A X)

def Detected (Z : Type u) [AddCommGroup Z] [Module B Z] (z : Z) (g : Z →+ X) : Prop :=
  ∃ (U : Type u) (_ : AddCommGroup U) (_ : Module E U) (_ : Module B U)
    (_ : IsScalarTower E B U) (_ : Module.Finite E U),
    Indecomposable B U ∧ ∃ (p : Z →ₗ[B] U) (i : U →ₗ[B] Z),
      p.comp i = LinearMap.id ∧ g (i (p z)) ∉ W

variable {E B W}

theorem descend_summand {Z : Type u} [AddCommGroup Z] [Module B Z] (z : Z) (g : Z →+ X)
    {P Q : Submodule B Z} (h : IsCompl P Q)
    (d : Detected B E W P (P.projectionOnto Q h z) (g.comp P.subtype.toAddMonoidHom)) :
    Detected B E W Z z g :=
  let ⟨U,_,_,_,_,_,ind,p,i,eq,hg⟩ := d
  ⟨U,_,_,_,inferInstance,inferInstance,ind,p.comp (P.projectionOnto Q h),P.subtype.comp i,
    LinearMap.ext fun x ↦ (congrArg p (Submodule.projectionOnto_apply_left h (i x))).trans
      (LinearMap.congr_fun eq x),hg⟩

theorem detect (E B : Type u) [Field E] [Ring B] [Algebra E B] {Z : Type u}
    [AddCommGroup Z] [Module B Z] [Module E Z] [IsScalarTower E B Z] [Module.Finite E Z]
    (z : Z) (g : Z →+ X) (h : g z ∉ W) : Detected B E W Z z g :=
  have nz : Nontrivial Z := ⟨z,0,fun e ↦ h ((congrArg g e).trans (map_zero _ ) ▸
    (W.zero_mem : (0 : X) ∈ W))⟩
  (em (Indecomposable B Z)).elim
    (fun hi ↦ ⟨Z,_,_,_,inferInstance,inferInstance,hi,LinearMap.id,LinearMap.id,rfl,h⟩)
    (fun hn ↦ Classical.byContradiction fun hd ↦
      hn ⟨nz,fun P Q hp ↦
        have step (U V : Submodule B Z) (hc : IsCompl U V) (hv : V ≠ ⊥) :
            g (U.projection V hc z) ∈ W :=
          Classical.byContradiction fun hu ↦
            have ne : U ≠ ⊤ := fun e ↦ hv (by simpa only [e,top_inf_eq] using hc.inf_eq_bot)
            have dec : finrank E U < finrank E Z :=
              Submodule.finrank_lt (s := U.restrictScalars E)
                (fun e ↦ ne ((Submodule.restrictScalars_eq_top_iff E B Z).mp e))
            haveI : Module.Finite E U := inferInstanceAs (Module.Finite E (U.restrictScalars E))
            hd (descend_summand z g hc (detect E B (U.projectionOnto V hc z)
              (g.comp U.subtype.toAddMonoidHom) hu))
        or_iff_not_imp_left.mpr fun hP ↦ Classical.byContradiction fun hQ ↦
          have he : g (P.projection Q hp z) + g (Q.projection P hp.symm z) = g z :=
            (map_add g _ _).symm.trans (congrArg g
              (LinearMap.congr_fun (Submodule.projection_add_projection_eq_id hp) z))
          h (he ▸ W.add_mem (step P Q hp hQ) (step Q P hp.symm hP))⟩)
termination_by finrank E Z
decreasing_by exact dec

end LiftingProblem.BT3.Descent
